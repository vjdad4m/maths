# Ten-point cardinality-weighted union-closed inequality: at most two nine-sets

This is a partial result for [MathOverflow 490051](https://mathoverflow.net/questions/490051).
Let `F` be a finite union-closed family using exactly ten points. If at most two
members have size nine, there is a point `x` for which

```text
sum(|A| + 1, A in F not containing x) <= sum(|A|, A in F containing x).
```

The entry point is `UnionClosedBoundary.cardinalityWeighted_ten_at_most_two_coatoms`
in `CardinalityTenTwoCoatom.lean`. The separate nine-point theorem is unconditional
for families using at most nine points. This ten-point result does not claim to settle
families having more than two nine-sets, nor the conjecture at arbitrary order.

## Verification structure

1. A singleton or pair is handled by the existing toggle and pair lemmas.
2. Complementing sets and examining the smallest omissions through each point gives
   a partition into cores and their attached points. Relabeling and sorting reduces
   the exactly-two-nine-set branch to 114 shapes. Lean checks the completeness of
   the enumerator and the cover of those shapes.
3. A family with a strictly negative score at every point would give a 0–1 model.
   Each set indicator is bounded by one, union closure gives
   `v(A) + v(B) - v(A ∪ B) <= 1`, and the score inequalities have right-hand
   side `-1`.
4. For 101 shapes one positive-margin integer linear certificate is sufficient.
   Twelve use a branching tree with integer certificates at the leaves. At a
   symmetry split, Lean checks that the relabelings preserve the shape and every
   previous assumption. The final shape reduces directly to the at-most-nine-point
   theorem by separating off one omission core.
5. Python and a numerical LP solver merely propose certificates. Lean checks the
   input inequalities and the strict integer margin. Its final axiom audit is
   `[propext, Classical.choice, Quot.sound]`.
