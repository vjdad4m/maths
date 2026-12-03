#!/usr/bin/env python3
"""Replay generated order-seven DAG sources with pinned Lean and Mathlib.

Run inside a matching built Mathlib checkout using lake env python3.
The generated tables propose witnesses; only successful Lean replay verifies them.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def plan(roots: list[Path], module: str) -> list[tuple[str, Path]]:
    sources = {f.stem: f for root in reversed(roots) for f in root.glob("*.lean")}
    seen, path = set(), set()
    order: list[tuple[str, Path]] = []

    def visit(m: str) -> None:
        if m in seen:
            return
        if m in path:
            raise RuntimeError(f"Local import cycle at {m}")
        path.add(m)
        source = sources[m]
        for dep in re.findall(r"^import (\S+)", source.read_text(encoding="utf-8"), re.M):
            if dep in sources:
                visit(dep)
        path.remove(m)
        seen.add(m)
        order.append((m, source))

    visit(module)
    return order


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path, help="directory with the generated Lean shards")
    parser.add_argument("module", nargs="?", default="DagSevenForcedFirstSlice")
    parser.add_argument("--lean-memory-mb", type=int, default=3500)
    parser.add_argument("--list-only", action="store_true")
    args = parser.parse_args()
    if not re.fullmatch(r"[A-Za-z0-9_]+", args.module):
        parser.error("Give a local Lean module name, without .lean.")
    root = Path(__file__).resolve().parent
    order = plan([args.generated.resolve(), root], args.module)
    if args.list_only:
        print("\n".join(m for m, _ in order))
        return
    with tempfile.TemporaryDirectory(prefix="dag-seven-replay-") as output:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [output] + ([env["LEAN_PATH"]] if env.get("LEAN_PATH") else [])
        )
        for i, (m, source) in enumerate(order, 1):
            print(f"[{i}/{len(order)}] {m}", flush=True)
            subprocess.run(
                ["lean", "-j1", "-M", str(args.lean_memory_mb), "-DwarningAsError=true", f"--root={source.parent}",
                 "-o", str(Path(output) / (m + ".olean")), str(source)],
                check=True,
                env=env,
            )


if __name__ == "__main__":
    main()
