# Fourteen four-element members on seven points

Let F be any finite union-closed family. If at least fourteen distinct
four-element subsets of a seven-point set T are members of F, then a
point of T satisfies the cardinality-weighted inequality. There is no
restriction on exterior points or on what other members of F look like.

In the general version, the seven coordinates can be disjoint nonempty
blocks of arbitrary and unequal cardinalities. Every member must contain
or avoid each block as a whole. Fourteen unions of four of the seven
blocks force a witness on a block representative, with the weighted
score using the original set sizes.

As an intermediate theorem, seven distinct four-element subsets of a
six-point set T already force a weighted witness on T, together with the
corresponding arbitrary tied-block version.

## Reduction and what Lean checks

Given 14 four-subsets of a seven-point set T, double counting the
missing incidences gives `14 * 3 = 42 = 7 * 6`. Either:

1. **Seven four-sets on six points**: some point `x ∈ T` is missed by at
   least seven of the 14 four-sets. Deleting `x` leaves at least seven
   four-sets on a six-point subset `T.erase x`. Taking complements
   inside the 15 four-subsets of a six-point set turns any seven
   four-sets into eight four-sets, reusing the checked 6,435-mask
   orbit cover from `CardinalityRankFourOrbitCover.lean` (24 orbits).
   Each orbit is discharged by an exact integer linear certificate
   checked by Lean (`CardinalitySevenOnSixCases0`–`5`, assembled in
   `CardinalitySevenFourOnSix.lean`).

2. **8-regular 14 four-sets on seven points**: every point of `T` misses
   exactly six of the 14 four-sets and therefore lies in exactly eight
   of them. Up to relabelling there are 311 such 8-regular families, and
   equal weights `u ≡ 1` work on every one of them for both the ordinary
   and intrinsic local scores. Rather than enumerating all 311 orbits in
   Lean, the proof establishes a single uniform local law
   (`regular_fourteen_on_seven_local_law`) valid for every 8-regular
   family `Q` on `Fin 7`:
   - Since `C(5, 4) = 5 < 6`, every six-element and seven-element subset
     of `Fin 7` belongs to `generatedFamily Q`. Thus every union-closed
     `Q`-stable local trace `J` contains every superset of size 6 or 7
     of any member of `J`.
   - If all members of `J` share a common point, both equal-weight
     scores are immediately nonnegative by elementary counting.
   - Otherwise `J` contains all seven 6-sets and the 7-set. Aligning the
     `k` singletons of `J` to `{0, ..., k - 1}` splits by `∅ ∈ J`
     (`c₀ ∈ {0, 1}`) and `k ∈ {0, ..., 7}`:
     - `k = 7` is immediate because `J` contains all non-empty sets;
     - `(c₀ = 1, k = 6)` is settled algebraically via Kruskal–Katona on
       six points (any eight triples on `Fin 6` have at least ten
       four-element supersets, proved in
       `CardinalityRegularFourteenKK.lean`);
     - the remaining 13 `(c₀, k)` cases are certified by 70 sparse exact
       integer linear programs (`CardinalityRegularFourteenCases0` and
       `CardinalityRegularFourteenCases1`) built from universal
       double-counting and pigeonhole bounds valid for every 8-regular
       `Q`, combined with `S_k × S_{7-k}` symmetry branching
       (`CardinalityRegularFourteenSymmetry.lean`).

The trace transfer (`CardinalityWeightedModuleTrace.lean` and
`CardinalityTiedLocalTransfer.lean`) lifts both local laws to arbitrary
ambient ground sets and arbitrary unequal tied block sizes.

The main declarations are:
- `cardinalityWeighted_seven_four_members_on_six` and
  `cardinalityWeighted_seven_four_tied_members_on_six` in
  `CardinalitySevenFourOnSix.lean`;
- `cardinalityWeighted_fourteen_four_members_on_seven` and
  `cardinalityWeighted_fourteen_four_tied_members_on_seven` in
  `CardinalityFourteenFourOnSeven.lean`.
