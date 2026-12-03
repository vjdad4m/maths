#!/usr/bin/env python3
"""Replay the archived Lean sources for the twelve-point two-pair profile."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

PREFIX = "CardinalityTwelveEightTwoTiedPairs"
THEOREM = PREFIX + "CompleteProfile"
SOURCE = Path(__file__).resolve().parent


def materialize(archive, temporary, checksum):
    """Accept an XZ file or a directory of numbered parts plus SHA256."""
    if archive.is_dir():
        digest = (archive / "SHA256").read_text().strip()
        names = sorted(archive.glob("part-*.bin"))
        expected = [f"part-{i:03}.bin" for i in range(len(names))]
        if not names or [p.name for p in names] != expected:
            raise ValueError("archive parts must be numbered consecutively")
        packed = temporary / "bundle.tar.xz"
        with packed.open("wb") as target:
            for part in names:
                with part.open("rb") as source:
                    shutil.copyfileobj(source, target)
        if checksum is not None and checksum != digest:
            raise ValueError("requested SHA-256 disagrees with archive manifest")
        archive, checksum = packed, digest
    if checksum and sha256(archive.read_bytes()).hexdigest() != checksum:
        raise ValueError("archive SHA-256 mismatch")
    return archive


def replay(archive, checksum, list_only, lean_memory_mb):
    with tempfile.TemporaryDirectory(prefix="twelve-two-pairs-") as tmp:
        dst = Path(tmp)
        archive = materialize(archive, dst, checksum)
        for f in SOURCE.glob("*.lean"):
            if not f.name.startswith(PREFIX):
                shutil.copyfile(f, dst / f.name)
        runner = "check-cardinality.py"
        shutil.copyfile(SOURCE / runner, dst / runner)
        seen = set()
        with tarfile.open(archive, "r:xz") as tf:
            for member in tf:
                name = member.name
                if (
                    not member.isfile()
                    or not re.fullmatch(PREFIX + r"[A-Za-z0-9_]*\.lean", name)
                    or name in seen
                    or not 0 <= member.size <= 8 * 1024**2
                ):
                    raise ValueError(f"invalid archive member: {name}")
                seen.add(name)
                with tf.extractfile(member) as source, (dst / name).open("wb") as target:
                    shutil.copyfileobj(source, target)
        if THEOREM + ".lean" not in seen:
            raise ValueError("archive does not contain the exported theorem")
        extra = ["--lean-memory-mb", str(lean_memory_mb)]
        if list_only:
            extra.append("--list-only")
        subprocess.run([sys.executable, str(dst / runner), THEOREM, *extra], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, default=SOURCE / "twelve-two-pairs-archive")
    p.add_argument("--sha256", help="expected archive hash (optional)")
    p.add_argument("--lean-memory-mb", type=int, default=3500)
    p.add_argument("--list-only", action="store_true", help="enumerate imports without running Lean")
    a = p.parse_args()
    if a.lean_memory_mb <= 0:
        p.error("--lean-memory-mb must be positive")
    replay(a.archive, a.sha256, a.list_only, a.lean_memory_mb)
