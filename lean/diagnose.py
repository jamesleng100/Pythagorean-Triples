"""Collect secondary errors after a failed lake build.

Run with lake env python3 diagnose.py. This is a diagnostic only. It reads
the unfinished modules together in memory, so it can report downstream
errors even when Lake skipped those modules. Only a regular build followed
by the declaration audit can certify a result.
"""

from pathlib import Path
import json
import re
import subprocess
import sys

IMPORT = re.compile(r"^import\s+([\w.]+)\s*$")
LIB = Path(".lake/build/lib/lean")


def modules():
    """Visit pending sources after their dependencies."""
    seen = set()
    ready = set()
    pending = []

    def visit(mod):
        if mod in seen:
            return
        seen.add(mod)
        path = Path(*mod.split("."))
        if not mod.startswith("Pythagorean.") or (LIB / path.with_suffix(".olean")).is_file():
            ready.add(mod)
            return
        src = path.with_suffix(".lean")
        lines = src.read_text().splitlines()
        for i, line in enumerate(lines):
            match = IMPORT.fullmatch(line)
            if match:
                visit(match[1])
                lines[i] = ""
        pending.append((src, lines))

    for line in Path("Pythagorean.lean").read_text().splitlines():
        if match := IMPORT.fullmatch(line):
            visit(match[1])
    return sorted(ready), pending


def main():
    ready, pending = modules()
    if not pending or len(pending) > 80:
        print(f"Skipping batch diagnostics for {len(pending)} unfinished sources.")
        return
    body = [f"import {mod}" for mod in ready]
    origins = {}
    for src, lines in pending:
        for i, line in enumerate(lines, 1):
            origins[len(body) + 1] = (src, i)
            body.append(line)
        if "noncomputable section" in lines and "end" not in lines:
            body.append("end")
    print(f"Secondary diagnostics for {len(pending)} files. Check each fix with lake build.")
    result = subprocess.run(
        ["lean", "--json", "--stdin"], input="\n".join(body) + "\n",
        text=True, stdout=subprocess.PIPE, check=False
    )
    for line in result.stdout.splitlines():
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            print(line)
            continue
        if msg.get("severity") != "error":
            continue
        pos = msg.get("pos", {})
        row = pos.get("line", 0)
        src, number = origins.get(row, ("<batch>", row))
        print(f"error: {src}:{number}:{pos.get('column', 0)}: {msg.get('data', line)}")
    sys.exit(result.returncode)


if __name__ == "__main__":
    main()

