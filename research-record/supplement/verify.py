"""Verify the archives without extracting files or running any archived program."""
import csv
from hashlib import sha256
from pathlib import Path, PurePosixPath
import tarfile
from collections import defaultdict
import sys
import re

root = Path(__file__).resolve().parent
if len(sys.argv) > 2:
    raise SystemExit("Usage: python3 verify.py [directory-containing-local-bundles]")
folder = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
expected = defaultdict(dict)
checked = set()
for line in (root / 'SHA256SUMS').read_text().splitlines():
    digest, name = line.split('  ', 1)
    if Path(name).name != name or name in checked or not re.fullmatch('[0-9a-f]{64}', digest):
        raise SystemExit('Unexpected name or digest')
    if name != 'inventory.tsv' and folder is None:
        checked.add(name)
        continue
    file = (root if name == 'inventory.tsv' else folder) / name
    if sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f'Checksum failed for {name}')
    checked.add(name)
with (root / 'inventory.tsv').open(encoding='utf-8', newline='') as f:
    for row in csv.DictReader(f, delimiter='\t'):
        name, key = row['archive'], row['path']
        path = PurePosixPath(key)
        if (name not in checked or key in expected[name] or path.is_absolute()
                or '..' in path.parts or str(path) != key):
            raise SystemExit(f'Invalid inventory entry {name} {key}')
        expected[name][key] = (int(row['bytes']), row['sha256'])
        if not re.fullmatch('[0-9a-f]{64}', row['sha256']) or int(row['bytes']) <= 0:
            raise SystemExit(f'Invalid size or hash in {key}')
if set(expected) | {'inventory.tsv'} != checked:
    raise SystemExit('The archive list has changed')
if folder is None:
    print(f'Supplement inventory   {sum(map(len,expected.values()))} entries. Bundles are local only.')
    raise SystemExit(0)
for name, files in expected.items():
    count = len(files)
    with tarfile.open(folder / name, mode='r|xz') as archive:
        for entry in archive:
            if not entry.isfile() or entry.name not in files:
                raise SystemExit(f'Unexpected archive entry {entry.name}')
            size, digest = files.pop(entry.name)
            if entry.size != size or sha256(archive.extractfile(entry).read()).hexdigest() != digest:
                raise SystemExit(f'Archive entry changed at {entry.name}')
    if files:
        raise SystemExit(f'Missing entries in {name}')
    print(f'{name}   {count} entries verified')
