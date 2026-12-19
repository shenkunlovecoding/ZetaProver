#!/usr/bin/env python3
"""Experimental CUDA recheck of checked ZP primitive traces, not a trust root."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = ROOT / 'target' / 'gpu'
BIN = TARGET / 'corpus'


def build(export):
    TARGET.mkdir(parents=True, exist_ok=True)
    deps = [HERE / item for item in ('corpus.cu', 'graph.cuh', 'trace.cuh', 'axioms.cuh',
                                     'export/tags.h', 'templates/program.inc')]
    if not BIN.exists() or any(p.stat().st_mtime_ns > BIN.stat().st_mtime_ns for p in deps):
        subprocess.run(['nvcc', '-std=c++17', '-O3', '-arch=native', '-Xcompiler=-march=native',
                        deps[0], '-o', BIN], check=True)
    if export:
        subprocess.run(['cargo', 'build', '-q', '--locked', '--release', '--target-dir', TARGET,
                        '--manifest-path', HERE / 'export/Cargo.toml'], check=True)


def extract(files, dest, verbose=False):
    start = time.perf_counter()
    with dest.open('wb') as out:
        proc = subprocess.run([TARGET / 'release/zp-gpu-export', *files], stdout=out,
                              stderr=subprocess.PIPE, text=True)
    if proc.returncode:
        raise SystemExit(proc.stderr)
    print(proc.stderr.strip() if verbose else proc.stderr.strip().splitlines()[-1])
    print(f'CPU check+export={time.perf_counter()-start:.3f}s', flush=True)


def run(path, rounds, queries=0, expect=0):
    res = subprocess.run([BIN, path, str(rounds), str(queries)])
    if res.returncode != expect:
        raise SystemExit(f'expected exit {expect}, got {res.returncode}')


def test(tmp):
    # Use a small real trace for each mutation. GPU must reject independently
    # of the CPU predicate. Recheck a valid suffix after changing its length.
    path = tmp / 'test.bin'
    sources = [ROOT / name for name in ('library/logic/and_comm.zp',
               'examples/zero_plus_universal.zp', 'library/set/choice_function.zp',
               'library/logic/imp_identity.zp')]
    extra = tmp / 'k.zp'
    extra.write_text('k = ax_K(p, q)\n')
    sources.append(extra)
    extract(sources, path)
    run(path, 1)
    run(path, 1, 4)
    data = path.read_bytes()
    nt, ns, root, goal, _, _, nh = struct.unpack_from('<7I', data)
    steps = 7+3*nt
    first = data[:4*(steps+6*ns+nh)]
    for label, word, value in [('target', 3, (goal+1) % nt), ('term cycle', 7, 1),
                               ('unknown rule', steps, 999), ('wrong projection', steps+6, 56),
                               ('forward edge', steps+3*6+2, 3), ('mask length', steps+5, 0),
                               ('bad hypothesis offset', steps+4, 0xffffffff),
                               ('bad root term', steps+root*6+1, nt),
                               ('hypothesis id', steps+6*ns, nt)]:
        bad = bytearray(first)
        struct.pack_into('<I', bad, word*4, value)
        if bad == first:
            raise AssertionError(label)
        print(f'expect rejection: {label}', flush=True)
        path.write_bytes(bad)
        run(path, 1, expect=1)
    path.write_bytes(data[:-4])
    run(path, 1, expect=2)
    path.write_bytes(data+bad)
    run(path, 1, 2, expect=1)

    # Use valid in-range IDs to distinguish semantic checks from bounds checks.
    offset = len(first)
    for label, opcode in [('rewrite', 4), ('choice without ZFC', 73)]:
        nt, ns, _, _, _, _, nh = struct.unpack_from('<7I', data, offset)
        end = offset + 4*(7+3*nt+6*ns+nh)
        bad = bytearray(data[offset:end])
        offset = end
        base = 4*(7+3*nt)
        rows = list(struct.iter_unpack('<6I', bad[base:base+ns*24]))
        if opcode == 4:
            i = next(i for i, (op, prop, _, b, _, _) in enumerate(rows)
                     if op in (4, 5) and prop != rows[b][1])
            struct.pack_into('<I', bad, base+i*24+4, rows[rows[i][3]][1])
        else:
            if not any(row[0] == opcode for row in rows):
                raise AssertionError('missing choice fixture')
            struct.pack_into('<I', bad, 4*4, 1)
        print(f'expect rejection: {label}', flush=True)
        path.write_bytes(bad)
        run(path, 1, expect=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='*', type=Path, help='resident scripts')
    parser.add_argument('--all', action='store_true', help='all library and examples scripts')
    parser.add_argument('--query', type=Path, action='append', default=[],
                        help='append a variable-length query; repeat for more queries')
    parser.add_argument('--save', type=Path, help='keep checked trace in a NEW file')
    parser.add_argument('--replay', type=Path, help='reuse locally exported batch, without Cargo')
    parser.add_argument('--query-tail', type=int, default=0,
                        help='treat last N replay records as variable-length queries')
    parser.add_argument('--rounds', type=int, default=11)
    parser.add_argument('--verbose', action='store_true', help='show primitive counts')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if not 1 <= args.rounds <= 1001:
        parser.error('rounds must be 1..1001')
    if args.query_tail < 0 or (args.query_tail and not args.replay):
        parser.error('--query-tail requires --replay and a nonnegative count')
    if args.replay and (args.save or args.files or args.all or args.query or args.self_test):
        parser.error('--replay expects only a cached batch and optional --rounds')
    if args.all and args.files:
        parser.error('choose --all or explicit files')
    if args.save and args.query:
        parser.error('--save is for static batches only')
    files = [p for d in ('library', 'examples') for p in sorted((ROOT / d).rglob('*.zp'))] \
        if args.all else args.files
    if not (files or args.query or args.self_test or args.replay):
        parser.error('pass --all, files, --query, --replay or --self-test')
    build(not args.replay)
    if args.replay:
        run(args.replay, args.rounds, args.query_tail)
        return
    with tempfile.TemporaryDirectory(dir=TARGET) as tmp:
        if args.self_test:
            test(Path(tmp))
            return
        path = Path(tmp) / 'checked.bin'
        extract(files + args.query, path, args.verbose)
        run(path, args.rounds, len(args.query))
        if args.save:
            with args.save.open('xb') as out:
                out.write(path.read_bytes())


if __name__ == '__main__':
    main()
