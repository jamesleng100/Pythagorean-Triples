"""Inventory the requested Lean targets without running the external project.

Run from a directory containing a checkout of the indicated source. The
inventory reads the import headers. It does not run Lean, Lake or Git.
"""

import collections
import pathlib
import re
import shutil
import sys

TARGETS = ["AffineElliott.FixedPrimeInverse", "AffineElliott.CyclicCut"]
IMPORT = re.compile(r"^\s*(?:(?:meta|public|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)", re.M)
BLOCK = re.compile(r"/-.*?-/", re.S)


def inventory(base, targets):
    base = pathlib.Path(base).resolve()
    local, other, sizes = {}, set(), {}
    stack = list(targets)
    while stack:
        name = stack.pop()
        if name in local or name in other:
            continue
        source = base.joinpath(*name.split(".")).with_suffix(".lean").resolve()
        if not source.is_relative_to(base):
            raise ValueError("Non-local source name")
        if not source.is_file():
            other.add(name)
            continue
        body = source.read_text()
        sizes[name] = len(body.encode())
        imports = IMPORT.findall(BLOCK.sub("", body))
        local[name] = imports
        stack.extend(imports)
    if set(targets) & other:
        raise ValueError("Missing entry point")
    return local, other, sizes


def summary(base, targets):
    graph, other, sizes = inventory(base, targets)
    counts = collections.Counter(name.partition(".")[0] for name in graph)
    print(f"Import inventory for {', '.join(targets)}")
    print(f"Source closure {len(graph)} files, {sum(sizes.values()):,} bytes")
    print(f"By library {sorted(counts.items())}")
    print("Largest files", sorted(sizes.items(), key=lambda p: -p[1])[:4])
    print("Other imports", sorted(set(n.partition(".")[0] for n in other)))
    print("Full Mathlib import", "Mathlib" in other)
    print("Available disk MiB", shutil.disk_usage(base).free // (1024 ** 2))
    for path in ["/proc/meminfo", "/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/cpu.max"]:
        file = pathlib.Path(path)
        if file.is_file():
            print(path, " ".join(file.read_text().splitlines()[:3]))


if __name__ == "__main__":
    summary(sys.argv[1], sys.argv[2:] or TARGETS)

