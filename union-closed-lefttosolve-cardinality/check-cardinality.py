#!/usr/bin/env python3
"""Replay a published cardinality-weighted theorem from a pinned Mathlib environment.

Example, from a Lean 4.33.1 Mathlib checkout:
    lake env python3 /path/to/union-closed-lefttosolve-cardinality/check-cardinality.py \
      CardinalityTenTwoCoatom

Only Lean checks the certificates. This script resolves local imports and
uses a separate output directory; it does not generate certificates.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


def plan(root: Path, module: str) -> list[str]:
    seen, path = set(), set()
    order: list[str] = []

    def visit(m: str) -> None:
        if m in seen:
            return
        if m in path:
            raise RuntimeError(f"Local import cycle at {m}")
        path.add(m)
        source = root / (m + ".lean")
        for dep in re.findall(r"^import (\S+)", source.read_text(encoding="utf-8"), re.M):
            if (root / (dep + ".lean")).is_file():
                visit(dep)
        path.remove(m)
        seen.add(m)
        order.append(m)

    visit(module)
    return order


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="?", default="CardinalityNineComplete")
    parser.add_argument("--lean-memory-mb", type=int, default=3500)
    parser.add_argument("--list-only", action="store_true")
    args = parser.parse_args()
    if args.lean_memory_mb <= 0:
        parser.error("--lean-memory-mb must be positive")
    if not re.fullmatch(r"[A-Za-z0-9_]+", args.module):
        parser.error("Give a local Lean module name, without .lean.")
    root = Path(__file__).resolve().parent
    order = plan(root, args.module)
    if args.list_only:
        print("\n".join(order))
        return
    with tempfile.TemporaryDirectory(prefix="cardinality-replay-") as output:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(
            [output] + ([env["LEAN_PATH"]] if env.get("LEAN_PATH") else [])
        )
        for i, m in enumerate(order, 1):
            print(f"[{i}/{len(order)}] {m}", flush=True)
            subprocess.run(
                ["lean", "-j1", "-M", str(args.lean_memory_mb), "-DwarningAsError=true", f"--root={root}",
                 "-o", str(Path(output) / (m + ".olean")), str(root / (m + ".lean"))],
                check=True,
                env=env,
            )


if __name__ == "__main__":
    main()
