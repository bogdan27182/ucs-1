"""Run the finite checks for the 344 ppm frequency bound."""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

ROOT = Path(__file__).resolve().parent


def inputs():
    expected = {}
    for line in (ROOT / 'inputs.sha256').read_text('ascii').splitlines():
        digest, name = line.split('  ', 1)
        assert name not in expected
        expected[name] = digest
    paths = {p.relative_to(ROOT).as_posix() for p in (ROOT / 'data').rglob('*')
             if p.is_file()}
    paths.update(p.name for p in ROOT.iterdir() if p.suffix in ('.py', '.c', '.tsv'))
    assert paths == set(expected), paths.symmetric_difference(expected)
    for name in sorted(paths):
        assert sha256((ROOT / name).read_bytes()).hexdigest() == expected[name], name
    print('PASS  SHA-256 for', len(paths), 'local files', flush=True)


def main():
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
        raise SystemExit('Assertions must be enabled. Unset PYTHONOPTIMIZE and omit -O.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, help='local copy of the pinned upstream file')
    options = parser.add_mutually_exclusive_group()
    options.add_argument('--inputs-only', action='store_true',
                         help='only check the local file inventory and digests')
    options.add_argument('--independent', action='store_true',
                         help='only run the separate C replay of the 303 inherited intervals')
    args = parser.parse_args()
    inputs()
    if args.inputs_only:
        return
    sys.dont_write_bytecode = True
    import upstream
    import check_core as C

    stages = ['check_common.py', 'check_clocks.py', 'check_more.py']
    if args.independent:
        stages = ['independent.py']
    with TemporaryDirectory() as di:
        work = Path(di).resolve()
        upstream.prepare(work, args.source)
        env = dict(os.environ, FREQUENCY_WORKDIR=str(work))
        for filename in stages:
            print('Running', filename, flush=True)
            start = time.monotonic()
            subprocess.run([sys.executable, '-ESBu', str(ROOT / filename)],
                           cwd=ROOT, env=env, check=True)
            print('PASS', filename, int(time.monotonic() - start), 'seconds', flush=True)
    if not args.independent:
        K = C.B + C.G + Q(1, 2)
        assert 0 < C.target < K
        bound = (1 - C.s) * K / (K - C.target)
        assert Q('.4043') < bound == Q(701604297, 1735355000)
        print('PASS  p_* >=', bound)


if __name__ == '__main__':
    main()
