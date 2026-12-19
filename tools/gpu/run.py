#!/usr/bin/env python3
"""Build and exercise the standalone experimental CUDA verifier."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
from pack import pack

ROOT = Path(__file__).resolve().parents[2]
BIN = ROOT / 'target/zp-gpu'
LOGIC = ROOT / 'library/logic'


def verify(data, copies, rounds, expected=None):
    result = subprocess.run([BIN, str(copies), str(rounds)], input=data)
    if expected is None:
        sys.exit(result.returncode)
    if result.returncode != expected:
        raise SystemExit(f'expected exit {expected}, got {result.returncode}')


def self_test():
    ref = ROOT / 'target/release/zetaprover'
    subprocess.run(['cargo', 'build', '--release', '-q'], cwd=ROOT, check=True)
    batch = bytearray()
    for name in ('imp_identity', 'imp_contraction', 'imp_permutation', 'contraposition',
                 'and_comm', 'and_idempotent', 'and_assoc'):
        path = LOGIC / (name + '.zp')
        subprocess.run([ref, 'check', path], check=True, stdout=subprocess.DEVNULL)
        print(name, flush=True)
        verify(pack(path), 131, 1, 0)
        batch.extend(pack(path))

    verify(batch, 19, 1, 0)
    batch[-4] = 1  # Only the last lane of the final stream is invalid.
    verify(batch, 1, 1, 1)

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'invalid.zp'
        for body in ('a = assume(p)\ncheck p',
                     'a = assume(p)\nb = deduct(@a, q)\ncheck (q p →)',
                     'a = assume(p)\nb = deduct(@a, p)\ncheck (p q →)',
                     'a = assume(p)\nb = assume((q r →))\nc = mp(@a, @b)\n'
                     'd = deduct(@c, p)\ne = deduct(@d, (q r →))\ncheck ((q r →) (p r →) →)'):
            path.write_text(body + '\n')
            result = subprocess.run([ref, 'check', path], capture_output=True)
            if result.returncode == 0:
                raise AssertionError(body)
            verify(pack(path), 5, 1, 1)

    data = pack(LOGIC / 'and_comm.zp')
    nt, ns, _ = struct.unpack_from('<III', data)
    base = 12 + 4*nt
    for label, offset, value in [
        ('term cycle', 12 + 2*4 + 1, 2), ('atom', 13, 255),
        ('unknown rule', base, 255), ('bad projection', base+8, 5),
        ('forward parent', base+3*8+1, 3), ('bad conclusion', base+3, 255),
        ('lost assumption', base+3*8+4, 0), ('open root', base+(ns-1)*8+4, 1),
        ('wrong target', 8, 0), ('nested OOB', 12+4*(nt-1)+2, 255),
    ]:
        print(label, flush=True)
        bad = bytearray(data)
        if bad[offset] == value:
            raise AssertionError('ineffective mutation')
        bad[offset] = value
        verify(bad, 131, 1, 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', type=Path, nargs='*', default=[LOGIC / 'and_assoc.zp'])
    parser.add_argument('--copies', type=int, default=1, help='synthetic replication, 1..262144')
    parser.add_argument('--rounds', type=int, default=21, help='median of 1..1001 samples')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    BIN.parent.mkdir(exist_ok=True)
    src = Path(__file__).with_name('check.cu')
    deps = (src, src.with_name('graph.cuh'))
    if not BIN.exists() or any(BIN.stat().st_mtime_ns < p.stat().st_mtime_ns for p in deps):
        subprocess.run(['nvcc', '-O3', '-arch=native', '-Xcompiler=-march=native',
                        src, '-o', BIN], check=True)
    if args.self_test:
        self_test()
        return
    start = time.perf_counter_ns()
    if not 1 <= args.copies * len(args.files) <= 262144 or not 1 <= args.rounds <= 1001:
        parser.error('require 1..262144 total proofs and 1..1001 rounds')
    try:
        data = b''.join(pack(path) for path in args.files)
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(f'cannot pack experimental subset: {exc}')
    print(f'sources={len(args.files)} pack_once={(time.perf_counter_ns()-start)/1000:.2f}us', flush=True)
    verify(data, args.copies, args.rounds)


if __name__ == '__main__':
    main()
