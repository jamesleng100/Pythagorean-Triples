"""Build a bounded subset of the two fixed-prime import closures.

Run under 'lake env' in the pinned AffineElliott checkout. Outputs are
kept in a separate directory. The regular Lake build never reuses them.
"""
from collections import Counter
from pathlib import Path
import os
import resource
import shutil
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))
from imports import inventory, TARGETS

OUT = Path(".lake/proof/lib/lean").resolve()


def ordered(graph):
    done = set()
    active = set()
    order = []

    def visit(name):
        if name in done or name not in graph:
            return
        if name in active:
            raise ValueError(f"Cyclic dependency at {name}")
        active.add(name)
        for dep in graph[name]:
            visit(dep)
        active.remove(name)
        order.append(name)
        done.add(name)

    for root in TARGETS:
        visit(root)
    return order


def available():
    return int(next(x for x in Path("/proc/meminfo").read_text().splitlines()
                    if x.startswith("MemAvailable:")).split()[1]) // 1024


def capacity():
    return available(), shutil.disk_usage(".").free // (1024 ** 2)


def output(name):
    return OUT.joinpath(*name.split(".")).with_suffix(".olean")


def compile_source(name):
    path = output(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    src = Path(*name.split(".")).with_suffix(".lean")
    cmd = ["lean", "-j1", "-M4096", "-R", ".", "-o", str(path), str(src)]
    start = time.monotonic()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    while True:
        try:
            log = p.communicate(timeout=2)[0]
            break
        except subprocess.TimeoutExpired:
            if min(capacity()) < 2048 or time.monotonic() - start > 600:
                p.terminate()
                p.communicate()
                raise RuntimeError(f"Stopped at the resource limit on {name}")
    if p.returncode or not path.is_file():
        print(log[-4000:])
        raise RuntimeError(f"{name} exited {p.returncode}")
    path.with_suffix(".checked").touch()


def main(limit):
    graph, other, sizes = inventory(".", TARGETS)
    order = ordered(graph)
    print(f"Plan covers {len(order)} modules, {sum(sizes.values()):,} source bytes")
    print("Libraries", Counter(m.partition(".")[0] for m in order))
    print("Other imports", sorted(set(n.partition(".")[0] for n in other)))
    print("Available memory and disk in MiB", capacity(), flush=True)
    OUT.mkdir(parents=True, exist_ok=True)
    os.environ["LEAN_PATH"] = str(OUT) + os.pathsep + os.environ.get("LEAN_PATH", "")
    pending = [m for m in order if not (
        output(m).with_suffix(".checked").exists() and output(m).is_file())]
    print(f"Pending {len(pending)}, requested {limit}", flush=True)
    start = time.monotonic()
    for i, name in enumerate(pending[:limit], 1):
        if min(capacity()) < 4096:
            raise RuntimeError("Less than 4 GiB available before starting a module")
        t = time.monotonic()
        compile_source(name)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 1024
        print(f"Scope {i} {name}, {time.monotonic()-t:.2f}s, peak {peak} MiB, "
              f"available {capacity()}", flush=True)
    files = [p for p in OUT.rglob("*") if p.is_file()]
    print("Output by suffix", Counter(p.suffix for p in files))
    print("Output bytes", sum(p.stat().st_size for p in files))
    print(f"Batch completed in {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main(int(sys.argv[1]))

