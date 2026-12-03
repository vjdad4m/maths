#!/usr/bin/env python3
"""Replay archived Lean sources for twelve-point peripheral profiles."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

PROFILES = {
    "nine": ("CardinalityTwelveNineTiedPairPeripheral", "twelve-nine-tied-pair-peripheral-archive", 5150),
    "eight": ("CardinalityTwelveEightTwoSingletonPeripheralTiedPair", "twelve-eight-singleton-peripheral-pair-archive", 3500),
    "eight-pair": ("CardinalityTwelveEightTiedPairTwoPeripheral", "twelve-eight-tied-pair-two-peripheral-archive", 4550),
    "six-pairs": ("CardinalityTwelveSixThreeTiedPairs", "twelve-six-three-tied-pairs-archive", 3500),
    "six-pair-pair": ("CardinalityTwelveSixTiedPairAndPairTwoPeripheral", "twelve-six-pair-pair-two-peripheral-archive", 3500),
    "six-pair-triple": ("CardinalityTwelveSixTiedPairAndTriplePeripheral", "twelve-six-pair-triple-peripheral-archive", 3500),
    "six-two-pair-attachments": ("CardinalityTwelveSixTwoTiedPairPeripheral", "twelve-six-two-pair-peripheral-archive", 3500),
    "six-pair-attached-triple": ("CardinalityTwelveSixTiedPairPeripheralAndTriple", "twelve-six-pair-peripheral-triple-archive", 3500),
    "six-triple-three-attached": ("CardinalityTwelveSixTiedTripleThreePeripheral", "twelve-six-triple-three-peripheral-archive", 3500),
    "six-four-two-attached": ("CardinalityTwelveSixTiedFourTwoPeripheral", "twelve-six-four-two-peripheral-archive", 3500),
    "six-five-attached": ("CardinalityTwelveSixTiedFiveOnePeripheral", "twelve-six-five-one-peripheral-archive", 3500),
    "six-single-attached-five": ("CardinalityTwelveSixSingletonPeripheralAndFive", "twelve-six-single-peripheral-five-archive", 3500),
    "six-single-four-attached": ("CardinalityTwelveSixSingletonAndFourPeripheral", "twelve-six-single-peripheral-four-peripheral-archive", 3500),
    "six-two-singles-four": ("CardinalityTwelveSixTwoSingletonPeripheralAndFour", "twelve-six-two-single-peripheral-four-archive", 3500),
    "six-single-two-four": ("CardinalityTwelveSixSingletonTwoPeripheralAndFour", "twelve-six-single-two-peripheral-four-archive", 3500),
    "six-single-pair-three": ("CardinalityTwelveSixSingletonPeripheralPairThree", "twelve-six-single-peripheral-pair-three-archive", 3500),
    "six-two-singles-triple-attached": ("CardinalityTwelveSixTwoSingletonPeripheralAndTriplePeripheral", "twelve-six-two-single-peripheral-triple-peripheral-archive", 3500),
    "six-three-singles-triple": ("CardinalityTwelveSixThreeSingletonPeripheralAndTriple", "twelve-six-three-single-peripheral-triple-archive", 3500),
    "six-one-single-two-triple": ("CardinalityTwelveSixSingletonPeripheralAndTripleTwoPeripheral", "twelve-six-single-peripheral-triple-two-peripheral-archive", 3500),
    "six-two-single-one-triple": ("CardinalityTwelveSixSingletonTwoPeripheralAndTriplePeripheral", "twelve-six-single-two-peripheral-triple-peripheral-archive", 3500),
    "six-two-varied-singles-triple": ("CardinalityTwelveSixSingletonOneTwoPeripheralAndTriple", "twelve-six-single-one-two-peripheral-triple-archive", 3500),
    "six-single-pair-pair-attached": ("CardinalityTwelveSixSingletonPeripheralPairPairPeripheral", "twelve-six-single-peripheral-pair-pair-peripheral-archive", 3500),
    "six-single-three-triple": ("CardinalityTwelveSixSingletonThreePeripheralAndTriple", "twelve-six-single-three-peripheral-triple-archive", 3500),
    "six-two-singles-two-pairs": ("CardinalityTwelveSixTwoSingletonPeripheralAndTwoPairs", "twelve-six-two-single-peripheral-two-pairs-archive", 3500),
    "six-single-two-peripheral-two-pairs": ("CardinalityTwelveSixSingletonTwoPeripheralAndTwoPairs", "twelve-six-single-two-peripheral-two-pairs-archive", 3500),
    "six-three-single-peripheral-pair-peripheral": ("CardinalityTwelveSixThreeSingletonPeripheralAndPairPeripheral", "twelve-six-three-single-peripheral-pair-peripheral-archive", 3500),
    "six-four-single-peripheral-pair": ("CardinalityTwelveSixFourSingletonPeripheralAndPair", "twelve-six-four-single-peripheral-pair-archive", 3500),
    "six-two-single-peripheral-pair-two-peripheral": ("CardinalityTwelveSixTwoSingletonPeripheralAndPairTwoPeripheral", "twelve-six-two-single-peripheral-pair-two-peripheral-archive", 3500),
    "six-single-two-peripheral-pair-two-peripheral": ("CardinalityTwelveSixSingletonTwoPeripheralAndPairTwoPeripheral", "twelve-six-single-two-peripheral-pair-two-peripheral-archive", 3500),
    "six-tied-pair-four-peripheral": ("CardinalityTwelveSixTiedPairFourPeripheral", "twelve-six-pair-four-peripheral-archive", 3500),
    "six-single-peripheral-pair-three-peripheral": ("CardinalityTwelveSixSingletonPeripheralAndPairThreePeripheral", "twelve-six-single-peripheral-pair-three-peripheral-archive", 3500),
    "six-single-one-two-peripheral-pair-peripheral": ("CardinalityTwelveSixSingletonOneTwoPeripheralAndPairPeripheral", "twelve-six-single-one-two-peripheral-pair-peripheral-archive", 3500),
    "six-two-single-one-two-peripheral-pair": ("CardinalityTwelveSixTwoSingletonOneTwoPeripheralAndPair", "twelve-six-two-single-one-two-peripheral-pair-archive", 3500),
    "six-single-one-two-three-peripheral": ("CardinalityTwelveSixSingletonOneTwoThreePeripheral", "twelve-six-single-one-two-three-peripheral-archive", 3500),
    "six_singleton_three_peripheral_and_pair_peripheral": ("CardinalityTwelveSixSingletonThreePeripheralAndPairPeripheral", "twelve-six-single-three-peripheral-pair-peripheral-archive", 3500),
    "six_singleton_one_three_peripheral_and_pair": ("CardinalityTwelveSixSingletonOneThreePeripheralAndPair", "twelve-six-single-one-three-peripheral-pair-archive", 3500),
    "six_two_singleton_double_peripheral_and_pair": ("CardinalityTwelveSixTwoSingletonDoublePeripheralAndPair", "twelve-six-two-single-double-peripheral-pair-archive", 3500),
    "six_three_singleton_peripheral_and_one_triple_peripheral": ("CardinalityTwelveSixThreeSingletonPeripheralAndOneTriplePeripheral", "twelve-six-three-single-peripheral-one-triple-peripheral-archive", 3500),
    "six_two_singleton_peripheral_and_two_double_peripheral": ("CardinalityTwelveSixTwoSingletonPeripheralAndTwoDoublePeripheral", "twelve-six-two-single-two-double-peripheral-archive", 3500),
    "six_three_singleton_double_peripheral": ("CardinalityTwelveSixThreeSingletonDoublePeripheral", "twelve-six-three-single-double-peripheral-archive", 3500),
    "six_four_singleton_peripheral_and_one_double_peripheral": ("CardinalityTwelveSixFourSingletonPeripheralAndOneDoublePeripheral", "twelve-six-four-single-peripheral-one-double-peripheral-archive", 3500),
    "six_all_singleton_peripheral": ("CardinalityTwelveSixAllSingletonPeripheral", "twelve-six-all-single-peripheral-archive", 3500),
}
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


def replay(profile, archive, checksum, list_only, lean_memory_mb):
    prefix, default_archive, default_memory = PROFILES[profile]
    theorem = prefix + "CompleteProfile"
    archive = archive if archive is not None else SOURCE / default_archive
    lean_memory_mb = lean_memory_mb if lean_memory_mb is not None else default_memory
    with tempfile.TemporaryDirectory(prefix="twelve-peripheral-") as tmp:
        dst = Path(tmp)
        archive = materialize(archive, dst, checksum)
        for f in SOURCE.glob("*.lean"):
            if not any(f.name.startswith(x[0]) for x in PROFILES.values()):
                shutil.copyfile(f, dst / f.name)
        runner = "check-cardinality.py"
        shutil.copyfile(SOURCE / runner, dst / runner)
        seen = set()
        with tarfile.open(archive, "r:xz") as tf:
            for member in tf:
                name = member.name
                if (
                    not member.isfile()
                    or not re.fullmatch(prefix + r"[A-Za-z0-9_]*\.lean", name)
                    or name in seen
                    or not 0 <= member.size <= 8 * 1024**2
                ):
                    raise ValueError(f"invalid archive member: {name}")
                seen.add(name)
                with tf.extractfile(member) as source, (dst / name).open("wb") as target:
                    shutil.copyfileobj(source, target)
        if theorem + ".lean" not in seen:
            raise ValueError("archive does not contain the exported theorem")
        extra = ["--lean-memory-mb", str(lean_memory_mb)]
        if list_only:
            extra.append("--list-only")
        subprocess.run([sys.executable, str(dst / runner), theorem, *extra], check=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=PROFILES)
    p.add_argument("--archive", type=Path)
    p.add_argument("--sha256", help="expected archive hash (optional)")
    p.add_argument("--lean-memory-mb", type=int)
    p.add_argument("--list-only", action="store_true", help="enumerate imports without running Lean")
    a = p.parse_args()
    if a.lean_memory_mb is not None and a.lean_memory_mb <= 0:
        p.error("--lean-memory-mb must be positive")
    replay(a.profile, a.archive, a.sha256, a.list_only, a.lean_memory_mb)
