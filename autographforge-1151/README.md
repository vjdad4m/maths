# Normalized row 1151: cubic planar saturation versus total domination

[Exact source row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1151) is false. The graph in [certificate.json](certificate.json) is connected and cubic on 18 vertices, with **minimum maximal matching size 7** and **total domination number 6**.

The six listed vertices total-dominate. No smaller set can do so: every vertex of a cubic graph can supply at most three open-neighborhood vertices. The seven listed matching edges form a maximal matching. To rule out size at most six, at each node branch on edges of a potential matching incident to one of the endpoints of the first still-uncovered edge. Any maximal matching continuing the branch must pick one such edge, and its endpoints must be unused. Lean proves completeness of that search before checking the closed computation. No MILP result is trusted in the proof.

The coordinates give a straight-line drawing. Lean uses integer determinants to show separation and then proves the corresponding claims for entire **real** line segments. Vertices are distinct, no edge passes through a nonincident vertex, and two distinct edges can meet only at a shared endpoint. This is a geometric planarity certificate rather than an appeal to a planarity checker.

The exact values, cubic connectedness, planar drawing and row disproof audit with strict Lean 4.33.1 and only the standard axioms.

## An unbounded gap in connected cubic planar graphs

The single witness amplifies to a connected family. In each copy remove the left port edge \(9--14\) and the right port edge \(5--8\), keeping the far left and far right edges at the ends. Join consecutive copies by edges \(5--9\) and \(8--14\). All graphs remain cubic and connected, and the same six vertices in each copy constitute a total dominating set. Cubicity gives the matching lower bound for total domination.

In **every** maximal matching, each block has at least 12 matched vertices. The only possible external-occupation masks for a block with exactly 12 use its left port vertex 9 in an external match and leave its right port vertex 5 externally unmatched. Two such blocks cannot be consecutive, as the same connector cannot be selected at just one end. Thus every pair of consecutive blocks contributes at least 25 matched vertices. The 16 local masks are checked by a complete kernel-evaluated search. With \(2k\) blocks, there are \(36k\) vertices, \(\gamma_t=12k\), and \(2\mu^*\ge25k\); the additive gap tends to infinity.

For the plane drawing, copies sit in disjoint vertical strips. Each connector has its interior in the open gap between two strips, and the two connectors in a gap are horizontal at distinct heights. Lean checks the full geometric drawing without overlaps or crossings, and checks the combined unbounded-family theorem.

### Strict replay

In this directory with Lean 4.33.1 and Mathlib available on `LEAN_PATH`, add this directory to that path and compile the modules in dependency order:

```sh
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for module in PlanarSaturation ChainGraph PlanarSaturationChain ChainMatching ChainStrip ChainPlanar; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" || exit 1
done
lean -DwarningAsError=true UnboundedPlanarSaturation.lean
```

All final theorems use only the standard axioms.
