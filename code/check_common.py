"""Verify the tail, the unmarked floors and all 303 inherited pair tests."""

from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Q
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import check_core as C
import upstream
import verify_price as V

if not __debug__:
    raise SystemExit('Enable assertions')


def parallel_pairs(base, tmp, groups):
    """Split the upper triangle of each group by row number modulo stride."""
    source = tmp / 'parallel.cpp'
    source.write_bytes((base / 'verify_profile.cpp').read_bytes())
    # Only the outer loop and the reported count change. The pair inequality
    # and the interval subdivision are exactly those of the pinned C++ file.
    upstream.change(source, [
        ('for(int i=0;i<N;i++)for(int j=i;j<N;j++){',
         'int row0=atoi(getenv("ROW0")),step=atoi(getenv("STEP"));\n'
         '    I checked=0;\n'
         '    for(int i=row0;i<N;i+=step)for(int j=i;j<N;j++){\n'
         '        ++checked;', 1),
        ('cout<<path<<": "<<N*(N+1)/2', 'cout<<path<<": "<<checked', 1),
    ])
    binary = tmp / 'atoms'
    subprocess.run(['g++', '-std=c++17', '-O3', '-include', 'cstdlib',
                    '-fsanitize=undefined', '-fno-sanitize-recover=all',
                    str(source), '-o', str(binary)], check=True)
    jobs = []
    for path, total in groups:
        size = int(path.read_text('ascii').splitlines()[0].split()[1])
        stride = (total + 449999) // 450000
        assert size * (size + 1) // 2 == total
        for first in range(stride):
            count = sum(size - i for i in range(first, size, stride))
            jobs.append((path, first, stride, count))

    def verify_rows(job):
        path, first, stride, count = job
        env = dict(os.environ, ROW0=str(first), STEP=str(stride))
        out = subprocess.check_output([str(binary), str(path)], env=env, text=True)
        pattern = re.escape(str(path)) + r': (\d+) pairs, (\d+) segments, max depth (\d+)'
        match = re.fullmatch(pattern, out.strip())
        assert match is not None, out
        actual, leaves, depth = map(int, match.groups())
        assert actual == count and leaves >= count and 0 <= depth <= 28
        return actual

    with ThreadPoolExecutor(max_workers=len(os.sched_getaffinity(0))) as pool:
        total = sum(pool.map(verify_rows, jobs))
    assert len(groups) == 50 and total == 143163573
    print('PASS  inherited (5.1) in 303 strips, 50 groups,', total, 'pairs')


def main(tmp):
    # tables() puts the temporary upstream directory first on sys.path.
    tables = upstream.tables()
    import core
    import verify as original

    assert Path(original.__file__).resolve().parent == upstream.location()
    assert core.B == C.B and core.CFG['s'] == C.s == V.s
    assert core.low == Q('.12') and core.mid == Q('.58')
    assert core.CFG['eta'] == Q('.03') and core.CFG['lam'] == V.lam
    assert C.G == Q('.123628') and C.gm == Q('.13507492448')
    assert C.target == Q('.000344') and C.w >= Q('.084745')
    assert C.theta == Q('.462') and C.c == Q('.1316')
    core.CFG.update(gamma=C.G, marked=C.gm)
    core.theta = C.theta
    original.RHO = C.target
    original.tail()
    print('PASS  tail at 344 ppm')
    paths, floors, count = core.plain_section(tables, tmp)
    assert len(floors) == 15 and count == 106704
    print('PASS  unmarked floors', len(floors), 'strips', count, 'corners')
    n = 0
    for label in core.LABELS:
        for path, raw, spec in tables.sheets(label, tmp):
            if label == 'M' and not spec['marked']:
                core.plain(raw)
            n += len(spec['rows'])
            paths.append(path)
    assert not tables.raw and len(paths) == 102 and n == 288
    groups = original.collect(paths, tmp)
    print('Checking', len(groups), 'groups of template pairs')
    parallel_pairs(upstream.location(), tmp, groups)


if __name__ == '__main__':
    with TemporaryDirectory() as di:
        main(Path(di))
