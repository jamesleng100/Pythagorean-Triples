"""Check the saved research files without running any of the historical scripts."""
import csv
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
for inventory in sorted(root.glob("20??-??-??/inventory.tsv")):
    folder = inventory.parent
    files = set()
    changed = []
    with inventory.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            path = folder / row["path"]
            if not path.resolve().is_relative_to(folder) or path in files:
                raise SystemExit(f"Invalid or repeated path {path}")
            data = path.read_bytes()
            if len(data) != int(row["archived_bytes"]):
                raise SystemExit(f"Size mismatch for {path}")
            if hashlib.sha256(data).hexdigest() != row["archived_sha256"]:
                raise SystemExit(f"Digest mismatch for {path}")
            if row["source_sha256"] != row["archived_sha256"]:
                changed.append(row["path"])
            files.add(path)
    present = {p for p in folder.glob("*/**/*") if p.is_file()
               and "__pycache__" not in p.parts}
    if files != present:
        raise SystemExit(f"Inventory mismatch in {folder}\n{files ^ present}")
    print(f"{folder.name}   {len(files)} files verified")
    for name in changed:
        print(f"  Adapted relative links in {name}")

# Check the published inventory without loading any archived data.
import json
import subprocess
import sys
from datetime import datetime

subprocess.run([sys.executable, str(root / 'supplement' / 'verify.py')], check=True)

chat = root / 'chat'
checks = (chat / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
if len(checks) != 2 or {r.split('  ', 1)[1] for r in checks} != {'transcript.txt', 'messages.jsonl'}:
    raise SystemExit('Unexpected transcript files')
for row in checks:
    digest, name = row.split('  ', 1)
    if hashlib.sha256((chat / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f'Conversation checksum failed for {name}')
with (chat / 'messages.jsonl').open(encoding='utf-8') as f:
    messages = [json.loads(line) for line in f]
if messages[0]['role'] != 'user' or messages[0]['text'].strip() != (root / 'prompt.txt').read_text(encoding='utf-8').strip():
    raise SystemExit('First message differs from the project prompt')
blocks = []
previous = None
for i, msg in enumerate(messages, 1):
    dt = datetime.fromisoformat(msg['utc'].replace('Z', '+00:00'))
    if (msg['number'] != i or msg['role'] not in {'user','assistant'}
            or (previous is not None and dt < previous) or not msg['text'].strip()):
        raise SystemExit(f'Invalid message at {i}')
    previous = dt
    block = f"[{i:04}] {msg['utc']}  {msg['role'].capitalize()}\n\n" + msg['text']
    for question in msg.get('questions', []):
        if question['title'] not in msg['text']:
            block += '\n' + question['title']
        for choice in question['options']:
            if choice not in msg['text']:
                block += '\n  • ' + choice
    blocks.append(block)
if ('\n\n'.join(blocks) + '\n').encode() != (chat / 'transcript.txt').read_bytes():
    raise SystemExit('Mismatch between the two conversation formats')
users = sum(x['role'] == 'user' for x in messages)
print(f'Conversation   {users} user and {len(messages)-users} assistant messages through {messages[-1]["utc"]}')

for name in ('partition-simple.tex', 'square-density.tex'):
    mark = b'\\section{A reduction for arbitrary multiplicative actions}'
    old = (root / 'editions' / name).read_bytes()
    new = (root.parent / name).read_bytes()
    if old[old.index(mark):] != new[new.index(mark):]:
        raise SystemExit(f'Proof text differs from the review copy of {name}')
    print(f'Proof text   {name} agrees with the review copy from the reduction onward')
