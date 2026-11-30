#!/usr/bin/env python3
"""Replay the local Lean dependency graph using an already built Mathlib."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

NAME = re.compile(r"Cardinality[A-Za-z0-9_]+\Z")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"depends on axioms:\s*\[([^\]]*)\]")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("roots", nargs="+", help="Lean module names, without .lean")
    cli.add_argument("--lean", default="lean", help="path to Lean 4.33.1")
    cli.add_argument("--jobs", type=int, default=1, help="simultaneous checks (default 1)")
    cli.add_argument("--out", type=Path, help="empty output directory; default is a fresh temp directory")
    args = cli.parse_args()
    if args.jobs < 1 or any(not NAME.fullmatch(root) for root in args.roots):
        cli.error("use a positive job count and valid Cardinality module names")

    here = Path(__file__).resolve().parent
    executable = shutil.which(args.lean)
    if executable is None:
        cli.error("Lean is not on PATH; pass --lean or use lake env")
    lean = os.path.abspath(executable)
    version = subprocess.check_output([lean, "--version"], text=True)
    if not re.search(r"\bversion 4\.33\.1\b", version):
        cli.error(f"expected Lean 4.33.1; got {version.strip()}")

    sources = {}
    deps = {}

    def gather(mod, stack=()):
        if mod in stack:
            raise ValueError("cyclic imports: " + " -> ".join((*stack, mod)))
        if mod in deps:
            return
        path = here / (mod + ".lean")
        if not path.is_file():
            raise FileNotFoundError(f"{mod}: missing {path.name}")
        sources[mod] = path
        children = set()
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                for item in line[7:].split("--", 1)[0].split():
                    if NAME.fullmatch(item):
                        children.add(item)
                        gather(item, (*stack, mod))
        deps[mod] = children

    for name in args.roots:
        gather(name)
    dest = args.out.resolve() if args.out is not None else Path(tempfile.mkdtemp(prefix="union-closed-replay-"))
    dest.mkdir(parents=True, exist_ok=True)
    if any(dest.iterdir()):
        cli.error("output directory must be empty for a clean replay")
    env = dict(os.environ)
    inherited = [os.path.abspath(p) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(dest), *inherited])
    print(f"Checking {len(deps)} modules; logs and .olean files: {dest}", flush=True)

    def check(name):
        log = dest / (name + ".log")
        with log.open("w", encoding="utf-8") as output:
            proc = subprocess.run(
                [lean, "-j1", "-DwarningAsError=true", "-o", str(dest / (name + ".olean")), sources[name].name],
                cwd=here, env=env, stdout=output, stderr=subprocess.STDOUT,
            )
        body = log.read_text(encoding="utf-8")
        reports = AXIOM_REPORT.findall(body)
        reported = {item.strip() for report in reports for item in report.split(",") if item.strip()}
        if proc.returncode or not (dest / (name + ".olean")).exists() or reported - AXIOMS:
            raise RuntimeError(f"{name}: verification failed; see {log}")
        if name in args.roots and not reports and "does not depend on any axioms" not in body:
            raise RuntimeError(f"{name}: no #print axioms result in {log}")
        return name

    finished = set()
    todo = set(deps)
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        running = set()
        while todo or running:
            ready = sorted(name for name in todo if deps[name] <= finished)
            for name in ready[: args.jobs - len(running)]:
                todo.remove(name)
                running.add(workers.submit(check, name))
            if not running:
                raise RuntimeError("could not resolve the local import graph")
            done, running = wait(running, return_when=FIRST_COMPLETED)
            for f in done:
                name = f.result()
                finished.add(name)
                print(f"[{len(finished)}/{len(deps)}] {name}", flush=True)
    for name in args.roots:
        body = (dest / (name + ".log")).read_text(encoding="utf-8").strip()
        print(f"\n{name} passed:\n{body}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        print(f"replay failed: {exc}", file=sys.stderr)
        sys.exit(1)
