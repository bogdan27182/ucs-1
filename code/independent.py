"""Replay the 303 inherited intervals separately with the MPFR C checker."""

from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import upstream

# Digest of the integer input used for the separate C replay in Section 8.
SHIFTED = '2432e3ddc10ef112d659fc137d542c382a36bd48bf531df576ea5e4f66288e6e'


def write_input(path):
    book = upstream.tables()
    sizes = {}
    with path.open('w', encoding='ascii') as out:
        print(303, file=out)
        for name, sheet in sorted(book.raw.items()):
            rows = [list(map(int, row.split())) for row in sheet]
            n, size, count = rows[0]
            assert size == n * (n - 1) // 2 and len(rows) == 3 + 3*size + 6*count
            for i in range(count):
                tag = f'{Path(name).stem}.{i}'
                assert tag not in sizes
                sizes[tag] = size
                print(tag, size, file=out)
                shifts = rows[3 + 3*size + 6*i + 5]
                assert len(shifts) == size
                for j, shift in enumerate(shifts):
                    L, f, w = rows[3 + 3*j:6 + 3*j]
                    assert len(L) == len(f) == len(w) == 4
                    print(*(x + shift for x in L), *f, *w, file=out)
    assert len(sizes) == 303 and sha256(path.read_bytes()).hexdigest() == SHIFTED
    print('PASS  shifted templates SHA-256', SHIFTED)
    return sizes


def check(tmp):
    source = upstream.ROOT / 'ten.c'
    exe = tmp / 'ten'
    path = tmp / 'profiles.txt'
    sizes = write_input(path)
    subprocess.run(['gcc', '-std=c17', '-O3', '-fsanitize=undefined',
                    '-fno-sanitize-recover=all', '-fopenmp', str(source),
                    '-lmpfr', '-lgmp', '-lm', '-o', str(exe)], check=True)
    with path.open('rb') as stream:
        out = subprocess.check_output([str(exe), '0', '1'], stdin=stream, text=True)
    total = 0
    for row in out.splitlines():
        if row.startswith('STRIP '):
            _, tag, size, pairs, *_ = row.split()
            n = sizes.pop(tag)
            assert int(size) == n and int(pairs) == n * (n + 1) // 2
            total += int(pairs)
    assert not sizes and total == 420490010
    assert out.splitlines()[-1] == f'PASS part 0/1 pairs {total}'
    print('PASS  independent C comparison in 303 strips,', total, 'pairs')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with TemporaryDirectory() as di:
        check(Path(di))
