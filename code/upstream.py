"""Use the pinned Shao–Zhou verifier and reconstruct the refined tables."""

from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import json
import shutil
import sys
import urllib.request
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'data'
COMMIT = '89ce975f63f5c2d6680535bca9ca1281b4c7088a'
URL = f'https://raw.githubusercontent.com/Puniru01/frankl-4042/{COMMIT}/certificate.zip'
PIN = 'd63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c'
SLOPES = [
    ('0.30672', '10'), ('0.31094', '7'), ('0.31479', '5.22'),
    ('0.31906', '4'), ('0.32056', '3.65'), ('0.32486', '3'),
    ('0.33333', '2.12'), ('0.33805', '1.8'), ('0.34336', '1.55'),
    ('0.349976', '1.38'), ('0.4256', '0')
]


def change(path, edits):
    """Fail if the pinned source does not match the requested substitutions."""
    text = path.read_text('ascii')
    for before, after, count in edits:
        assert text.count(before) == count, before
        text = text.replace(before, after)
    path.write_text(text, 'ascii')


def prepare(work, source):
    """Only the temporary copy is changed. All proof routines come from the pin."""
    if source is None:
        print('Fetching Shao–Zhou at', COMMIT, flush=True)
        with urllib.request.urlopen(URL, timeout=90) as stream:
            raw = stream.read()
    else:
        raw = source.read_bytes()
    if sha256(raw).hexdigest() != PIN:
        raise ValueError('Wrong SHA-256 for the Shao–Zhou dependency')
    print('Verified Shao–Zhou SHA-256', PIN, flush=True)
    with ZipFile(BytesIO(raw)) as z:
        z.extractall(work)
    base = work / 'certificate'
    shutil.copyfile(DATA / 'tail/reports.json', base / 'data/weightedgain124.json')
    shutil.copyfile(DATA / 'tail/moments.json', base / 'data/duogain124.json')

    # Use the reserve, first intercept and eleven supporting lines of Section 7.
    # Update the three expected counts after the five refinements below.
    driver = base / 'verify.py'
    text = driver.read_text('ascii')
    old = text[text.index('    slopes = '):text.index('    common = ')]
    change(driver, [
        ("Q('.09')", "Q('.084745')", 2),
        ("Q('.315')", "Q('.305')", 2),
        (old, f'    slopes = [[Q(x),Q(y)] for x,y in {SLOPES!r}]\n', 1),
        ('len(out)==46', 'len(out)==50', 1),
        ('46841663', '143163573', 1),
    ])
    change(base / 'core.py', [('count==89100', 'count==106704', 1)])
    return base


def location():
    return Path(os.environ['FREQUENCY_WORKDIR']) / 'certificate'


def line(values):
    return ' '.join(map(str, values))


def refine(raw, index, codes):
    """Bisect every mesh interval and select one old template per new cell."""
    n, size, k = map(int, raw[0].split())
    assert 0 <= index < k and size == n * (n - 1) // 2
    assert len(raw) == 3 + 3 * size + 6 * k
    points = list(map(int, raw[2].split()))
    assert len(points) == n
    grid = sorted(points + [(a + b) // 2 for a, b in zip(points, points[1:])])
    m = len(grid)
    assert len(codes) == m * (m - 1) // 2
    out = [line([m, len(codes), 1]), raw[1], line(grid)]
    start = 3 + 3 * size + 6 * index
    shifts = raw[start + 5].split()
    assert len(shifts) == size
    moved = []
    for code in codes:
        j = code if code >= 0 else -1 - code
        assert 0 <= j < size
        for row in raw[3 + 3*j:6 + 3*j]:
            a, b, c, d = row.split()
            out.append(line([a, c, b, d]) if code < 0 else row)
        moved.append(shifts[j])
    # The pair test skips the multiplier fields. The plain multipliers come
    # from plain.json. Both M and R use fresh multipliers for each price band.
    out += [raw[start], '0 0 0 0', *([line([0] * m)] * 3), line(moved)]
    return out


def tables():
    """Build the same 102 tables for all three stages of the verification."""
    sys.path.insert(0, str(location()))
    import core

    book = core.Archive()
    maps = {}
    for record in (DATA / 'refinements.txt').read_text('ascii').splitlines():
        label, stem, index, *codes = record.split()
        key = label, stem, int(index)
        assert key not in maps
        maps[key] = list(map(int, codes))
    for label, stem in [('plain', 's07'), ('M', 'b05'), ('R1', 'b05')]:
        raw = book.raw.pop(f'{label}-{stem}.txt')
        spec = book.strips[label].pop(stem)
        for i, row in enumerate(spec['rows']):
            part = stem if len(spec['rows']) == 1 else stem + chr(97 + i)
            key = f'{label}-{part}.txt'
            assert part not in book.strips[label] and key not in book.raw
            book.strips[label][part] = dict(spec, rows=[row])
            book.raw[key] = refine(raw, i, maps.pop((label, stem, i)))
    assert not maps and len(book.raw) == 102

    # These two original labels specify which branches use nonconstant marks.
    # The actual mixing weights are set in check_core.py and check_more.py.
    for family in core.LABELS:
        for d in book.strips[family].values():
            tag = d.pop('gamma')
            assert tag in (12400000000, 13626373627)
            d['marked'] = (tag == 13626373627)

    plain = json.loads((DATA / 'plain.json').read_text('ascii'))
    assert set(plain) == set(book.strips['plain'])
    for stem, data in plain.items():
        row, = book.strips['plain'][stem]['rows']
        row['base'] = data['base']
        raw = book.raw[f'plain-{stem}.txt']
        n, _, k = map(int, raw[0].split())
        v = data['v']
        assert k == 1 and len(v) == 1 + 3 * n
        assert all(type(x) is int for x in [data['base'], *v])
        raw[-5] = line([v[0], 0, 0, 0])
        for i in range(3):
            raw[-4 + i] = line(v[1 + i*n:1 + (i+1)*n])
    return book
