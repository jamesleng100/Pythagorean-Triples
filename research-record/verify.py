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
