# The cardinality-weighted union-closed inequality on at most ten points

This folder addresses the [cardinality-weighted problem](https://mathoverflow.net/questions/490051),
not the unrestricted union-closed sets conjecture. The entry point for
the bounded theorem is `UnionClosedBoundary.cardinalityWeighted_ten` in
`CardinalityTenCompleteStrong.lean`.

For a nonempty finite union-closed family with at least one nonempty member
and at most ten used elements, there is an element x such that

    sum(|A| + 1 for A missing x) <= sum(|A| for A containing x).

The result includes all smaller orders. Nothing here settles arbitrary
ground-set size.

## How the proof fits together

- Families containing a singleton or pair are settled by the toggle and
  pair lemmas. The top set is in the family by union closure.
- In the remaining families the smallest omissions generate a partition
  into core blocks with attached elements. After relabeling and sorting,
  membership of a set is possible only on the allowed masks of its
  omission profile. The generic encoding proof is in
  `CardinalityFiniteOmissionShape.lean`.
- There are 500 sorted profiles on ten points. All profiles with fewer
  than ten nine-element members are dispatched by
  `CardinalityTenAtMost9.lean`, using small-order lifts and normalized
  integer linear certificates.
- The remaining profile, with all ten nine-element sets present, uses a
  branching certificate. The leaves are checked integer linear
  combinations. Symmetry steps are accepted only after Lean checks that
  the relabelings preserve the profile and all prior assumptions.
- The last certificate also uses a graph-style clique inequality. If
  distinct masks in a list have a common pairwise union U, then at most
  one can be chosen when U is absent. More generally, for a list of k
  distinct masks, its selected count is at most 1 + (k - 1) v(U).
  That rule is derived from the binary union-closure model, not assumed.
  Separate direct results in `CardinalityTenUniqueFive.lean` explain the
  zero- and one-five-set branches using parity and incidence counting.

## Replay and trust

Use the pinned Lean 4.33.1 Mathlib environment. From a checkout with
Mathlib already built:

    lake env python3 /path/to/union-closed-lefttosolve-cardinality/check-cardinality.py CardinalityTenCompleteStrong

The external numerical solver was only a source of candidate certificates.
The verifier checks allowable masks, valid integer rows and their strict
infeasibility margin. The final theorem's axiom audit lists only
`propext`, `Classical.choice`, and `Quot.sound`.
