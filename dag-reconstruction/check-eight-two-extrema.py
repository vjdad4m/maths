#!/usr/bin/env python3
"""Replay the exact 23-arc two-source and two-sink order-eight Lean proof from its source archive."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
REPLAY = "DagEightTwoExtremaChecked"

def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean-memory-mb", type=int, default=3000)
    p.add_argument("--list-only", action="store_true")
    args = p.parse_args()
    if args.lean_memory_mb <= 0:
        p.error("--lean-memory-mb must be positive")
    data = ROOT / "dag-eight-two-extrema-archive"
    parts = sorted(data.glob("part-*.bin"))
    if not parts or [part.name for part in parts] != [f"part-{i:03}.bin" for i in range(len(parts))]:
        raise ValueError("archive parts must be numbered consecutively")
    payload = b"".join(part.read_bytes() for part in parts)
    if sha256(payload).hexdigest() != (data / "SHA256").read_text().strip():
        raise ValueError("archive SHA-256 mismatch")
    with tempfile.TemporaryDirectory(prefix="dag-eight-two-extrema-sources-") as tmp:
        dst = Path(tmp)
        packed = dst / "two-extrema.tar.xz"
        packed.write_bytes(payload)
        seen = set()
        with tarfile.open(packed, "r:xz") as tf:
            for m in tf:
                if (
                    not m.isfile()
                    or not re.fullmatch(r"DagEightTwoExtrema[A-Za-z0-9_]*\.lean", m.name)
                    or m.name in seen
                    or m.size > 2**20
                ):
                    raise ValueError(f"invalid source member {m.name}")
                seen.add(m.name)
                with tf.extractfile(m) as source, (dst / m.name).open("wb") as target:
                    shutil.copyfileobj(source, target)
        if REPLAY + ".lean" not in seen:
            raise ValueError("archive omits the top-level theorem")
        if (dst / (REPLAY + ".lean")).read_bytes() != (ROOT / (REPLAY + ".lean")).read_bytes():
            raise ValueError("archived top-level theorem differs from the exported theorem")
        flags = ["--lean-memory-mb", str(args.lean_memory_mb)]
        if args.list_only:
            flags.append("--list-only")
        subprocess.run(
            [sys.executable, str(ROOT / "check-seven.py"), str(dst), REPLAY, *flags], check=True
        )

if __name__ == "__main__":
    main()
