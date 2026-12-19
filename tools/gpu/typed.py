#!/usr/bin/env python3
"""Build or replay local experimental typed certificates. Not an official checker."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / 'target/gpu'
VERIFY = OUT / 'typed'
WITNESS = OUT / 'release/zp-gpu-witness'


def build(replay):
    OUT.mkdir(parents=True, exist_ok=True)
    deps = [HERE / name for name in ('typed.cu', 'typed.cuh', 'arena.hpp', 'trace.cuh',
            'axioms.cuh', 'export/tags.h', 'templates/program.inc', 'graph.cuh')]
    if not VERIFY.exists() or any(p.stat().st_mtime_ns > VERIFY.stat().st_mtime_ns for p in deps):
        subprocess.run(['nvcc', '-std=c++17', '-arch=native', '-O3', '-Xcompiler=-march=native',
                        deps[0], '-o', VERIFY], check=True)
    if not replay:
        subprocess.run(['cargo', 'build', '--locked', '--release', '-q', '--target-dir', OUT,
                        '--manifest-path', HERE / 'witness/Cargo.toml'], check=True)


def emit(command, dest, label):
    start = time.perf_counter()
    with dest.open('wb') as out:
        proc = subprocess.run(command, stdout=out, stderr=subprocess.PIPE, text=True)
    if proc.returncode:
        raise SystemExit(f'{label} failed: {proc.stderr}')
    print(f'{label}={time.perf_counter()-start:.3f}s bytes={dest.stat().st_size}', flush=True)


def verify(raw, witness, rounds=1, sharing=True, rejection=None):
    run = subprocess.run([VERIFY, raw, witness, str(rounds), str(int(sharing))],
                         text=True, capture_output=True)
    if rejection is not None:
        if run.returncode != 1 or not any('GPU rejected ' + r in run.stderr for r in rejection.split('|')):
            raise SystemExit(f'expected GPU rejection ({rejection}): {run}')
        print(run.stderr.strip(), flush=True)
    else:
        if run.returncode:
            raise SystemExit(run.stderr or f'verifier failed: {run.returncode}')
        print(run.stdout.strip(), flush=True)
    return dict(pair.split('=', 1) for pair in run.stdout.split() if '=' in pair)


def tests(producer, tmp):
    raw, evidence = tmp / 'trace', tmp / 'sorts'
    scripts = []
    for i, source in enumerate((
        'h = assume(p)\nr = deduct(@h, p)\ncheck (p p →)',
        'r = ax_eq_refl((p succ))',
        'theory zf\nr = ax_eq_refl((p p ∈))',
        'theory zfc\nr = ax_eq_refl((p p ∈))',
        'r = ax_I(0)\ns = ax_I(False)',
    )):
        path = tmp / f'proof{i}.zp'
        path.write_text(source+'\n')
        scripts.append(path)
    emit([producer, *scripts, *scripts], raw, 'producer')
    emit([WITNESS, raw], evidence, 'witness')
    shared = verify(raw, evidence)
    private = verify(raw, evidence, sharing=False)
    if not int(shared['arena_terms']) < int(private['arena_terms']) == int(shared['local_terms']):
        raise AssertionError('expected ground sharing')
    # The first script contains one parameter and no other atom besides IMP.
    # The proof-specific parameter must NOT be shared across equal scripts.
    emit([producer, scripts[0], scripts[0]], raw, 'producer')
    emit([WITNESS, raw], evidence, 'witness')
    stats = verify(raw, evidence)
    if int(stats['local_terms']) - int(stats['arena_terms']) != 1:
        raise AssertionError('private term escaped')
    pristine = evidence.read_bytes()
    nt, nw = struct.unpack_from('<2I', pristine)
    first = 2+2*nt
    for label, word, value in [('type|witness', 2+2*3, 3), ('witness', first+1, nt),
                               ('witness', first+2, 0), ('inference', first+4*nw, nw)]:
        bad = bytearray(pristine)
        struct.pack_into('<I', bad, 4*word, value)
        evidence.write_bytes(bad)
        verify(raw, evidence, rejection=label)
    # Append a second atom derivation for the private p with a different type.
    # Even unreachable rows must satisfy the one-sort-per-parameter constraint.
    end = 4*(first+4*nw)
    bad = bytearray(pristine)
    param = struct.unpack_from('<I', bad, 4*first)[0]
    struct.pack_into('<I', bad, 4, nw+1)
    bad[end:end] = struct.pack('<4I', param, 1, 0xffffffff, 0xffffffff)
    evidence.write_bytes(bad)
    verify(raw, evidence, rejection='witness')
    # A locally invalid ID must not become legal because a second proof exists.
    bad = bytearray(pristine)
    local_terms = struct.unpack_from('<I', raw.read_bytes())[0]
    struct.pack_into('<I', bad, 4*first, local_terms)
    evidence.write_bytes(bad)
    invalid = subprocess.run([VERIFY, raw, evidence, '1', '1'], capture_output=True)
    if invalid.returncode != 2 or b'term reference' not in invalid.stderr:
        raise AssertionError('cross-document reference was not isolated')
    emit([producer, scripts[2], scripts[3]], raw, 'producer')
    emit([WITNESS, raw], evidence, 'witness')
    stats = verify(raw, evidence)
    if stats['local_terms'] != stats['arena_terms']:
        raise AssertionError('theory leak')

    # Invalid yet well-sorted MP. Make sure the exact bad edge was emitted,
    # not just an unrelated damaged certificate or an exporter exit code.
    bad = tmp / 'bad-mp.zp'
    bad.write_text('a = assume(p)\nb = assume((q r →))\nc = mp(@a, @b)\n'
                   'd = deduct(@c, p)\ne = deduct(@d, (q r →))\ncheck ((q r →) (p r →) →)\n')
    emit([producer, bad], raw, 'speculative-bad-mp')
    data = raw.read_bytes()
    nt, ns, root, goal, _, _, nh = struct.unpack_from('<7I', data)
    terms = list(struct.iter_unpack('<3I', data[28:28+12*nt]))
    rows = list(struct.iter_unpack('<6I', data[28+12*nt:28+12*nt+24*ns]))
    _, fn, rhs = terms[rows[1][1]]
    if not (ns == 5 and root == 4 and rows[4][1] == goal and rows[4][5] == 0
            and [x[0] for x in rows] == [8, 8, 1, 9, 9] and rows[2][1:4] == (rhs, 0, 1)
            and terms[fn][2] != rows[0][1] and len(data) == 28+12*nt+24*ns+4*nh):
        raise AssertionError('wrong bad-MP trace')
    emit([WITNESS, raw], evidence, 'witness')
    verify(raw, evidence, rejection='inference')
    # No check statement: the raw producer must not perform the theorem sort gate.
    bad.write_text('r = ax_eq_refl((False succ))\n')
    emit([producer, bad], raw, 'speculative-bad-sort')
    ill_sorted = subprocess.run([WITNESS, raw], capture_output=True)
    if not ill_sorted.returncode or b'sort mismatch' not in ill_sorted.stderr:
        raise AssertionError('ill-sorted candidate must fail witness construction')
    print('typed self-test passed')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('scripts', nargs='*', type=Path)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--all', action='store_true')
    mode.add_argument('--self-test', action='store_true')
    mode.add_argument('--replay', type=Path, help='directory with trace and sorts')
    mode.add_argument('--raw', type=Path, help='already elaborated V2-format trace')
    p.add_argument('--save', type=Path, help='new directory to keep trace and sorts')
    p.add_argument('--no-share', action='store_true')
    p.add_argument('--rounds', type=int, default=11)
    args = p.parse_args()
    if (not 1 <= args.rounds <= 1001 or bool(args.scripts) == bool(
            args.all or args.self_test or args.replay or args.raw) or
            (args.save and (args.replay or args.self_test or args.save.exists()))):
        p.error('choose one input, 1..1001 rounds, and optionally a NEW --save directory')
    build(args.replay)
    if args.replay:
        verify(args.replay / 'trace', args.replay / 'sorts', args.rounds, not args.no_share)
        return
    with tempfile.TemporaryDirectory(dir=OUT) as temp:
        work = Path(temp)
        raw, evidence = args.raw or work / 'trace', work / 'sorts'
        if not args.raw:
            import speculative
            producer = speculative.build()
            if args.self_test:
                tests(producer, work)
                return
            files = [path for folder in ('library', 'examples')
                     for path in sorted((ROOT / folder).rglob('*.zp'))] if args.all else args.scripts
            emit([producer, *files], raw, 'speculative')
        emit([WITNESS, raw], evidence, 'witness')
        verify(raw, evidence, args.rounds, not args.no_share)
        if args.save:
            import shutil
            args.save.mkdir()
            shutil.copyfile(raw, args.save / 'trace')
            shutil.copyfile(evidence, args.save / 'sorts')


if __name__ == '__main__':
    main()
