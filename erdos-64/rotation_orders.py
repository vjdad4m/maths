"""Run one independent search for each permitted cycle length."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

def allowed(n):
    return 2 ** (2*n - 1).bit_length() > 3*n


def run(cmd, n):
    raw = subprocess.check_output([cmd, str(n)], text=True).split()
    if len(raw) != 5 or raw[0] != str(n) or raw[3] != "0":
        raise RuntimeError(f"unresolved length {n}: {raw}")
    return tuple(map(int, raw[:4]))


def main():
    cmd = str(Path(sys.argv[1]).resolve())
    workers = int(sys.argv[2])
    lengths = [n for n in range(3, 513) if allowed(n)]
    if not lengths or lengths[-1] != 341:
        raise RuntimeError("length range mismatch")
    with ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = {n: pool.submit(run, cmd, n) for n in lengths}
        print("length nodes max_depth survivors", flush=True)
        for n in lengths:
            print(*jobs[n].result(), flush=True)


if __name__ == "__main__":
    main()
