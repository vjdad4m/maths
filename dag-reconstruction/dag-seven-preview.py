"""Emit a bounded, independently checkable sample of the order-seven certificates."""
import argparse
import pathlib
import struct
from collections import defaultdict
from functools import lru_cache

N = 1 << 21
M = 1 << 15
MASK = (1 << 64) - 1
BITS = 14
BUCKETS = 1 << BITS
WIDTH = 86 - BITS

def bit(i, j):
    return j * (j - 1) // 2 + i

def deleted(m, p):
    s = 0
    for j in range(6):
        for i in range(j):
            s |= (m >> bit(i + (i >= p), j + (j >= p)) & 1) << bit(i, j)
    return s

def digits(p):
    for _ in range(7):
        yield p % 7
        p //= 7

def inverse_for(p):
    f = list(digits(p))
    assert sorted(f) == list(range(7))
    return sum(f.index(j) * 7**j for j in range(7))

def eqmask(m, r, p):
    f = list(digits(p))
    def adj(m, a, b):
        return a < b and m >> bit(a, b) & 1
    return all(adj(m, i, j) == adj(r, f[i], f[j])
               for i in range(7) for j in range(7))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=pathlib.Path)
    parser.add_argument("output", type=pathlib.Path)
    parser.add_argument("--start", type=lambda n:int(n,0), default=0x1af000)
    parser.add_argument("--count", type=int, default=128)
    args = parser.parse_args()
    buf = args.data.read_bytes()
    assert buf[:8] == b"DAG7CERT"
    nr, = struct.unpack_from("<I", buf, 8)
    d = memoryview(buf)
    ts = struct.unpack_from("<"+"Q"*M, d, 12)
    start_rep = 12 + 8*M + 4*N
    reps = dict(struct.iter_unpack("<QI",d[start_rep:]))
    assert len(reps) == nr and 0 <= args.start < args.start+args.count <= N
    selected_masks = range(args.start,args.start+args.count)
    tkeys = {deleted(m,p) for m in selected_masks for p in range(7)}
    used = {sum(ts[deleted(m,p)] for p in range(7)) & MASK for m in selected_masks}
    included_buckets = {k % BUCKETS for k in used}
    bk = defaultdict(list)
    for k,r in sorted(reps.items()):
        if k % BUCKETS in included_buckets:
            bk[k % BUCKETS].append(((k // BUCKETS + 1)<<21)|r)
    witnesses = []
    for m in selected_masks:
        p, = struct.unpack_from("<I", d, 12+8*M+4*m)
        assert eqmask(m,reps[sum(ts[deleted(m,b)] for b in range(7)) & MASK],p)
        witnesses.append(p|(inverse_for(p)<<20))
    with args.output.open("w") as f:
        print("import DagSevenBase\n\nnamespace DagSeven\nset_option maxRecDepth 100000\n",file=f)
        print("def pilotTag : Nat → Nat",file=f)
        for k in sorted(tkeys): print(f"  | {k} => 0x{ts[k]:x}",file=f)
        print("  | _ => 0\n",file=f)
        print("def pilotBucket : Nat → Nat",file=f)
        for k in sorted(bk):
            w = sum(t<<(WIDTH*j) for j,t in enumerate(bk[k]))
            print(f"  | {k} => 0x{w:x}",file=f)
        print("  | _ => 0\n",file=f)
        print("def pilotWitness : Nat → Nat",file=f)
        for m,p in zip(selected_masks,witnesses):
            print(f"  | {m} => 0x{p:x}",file=f)
        print("  | _ => 0\n",file=f)
        print(f"def pilotStart : Nat := {args.start}",file=f)
        print(f"def pilotCount : Nat := {args.count}",file=f)
        print(f"def pilotBucketFuel : Nat := {max(map(len,bk.values()))}",file=f)
        print("\nend DagSeven",file=f)

if __name__ == "__main__":
    main()
