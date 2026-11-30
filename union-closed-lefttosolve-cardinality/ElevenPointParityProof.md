# Eleven points, every ten-set, and at most one five-set

The [cardinality-weighted inequality](https://mathoverflow.net/questions/490051)
holds in this branch by direct counting. The Lean entry point is
`cardinalityWeighted_eleven_all_coatoms_at_most_one_five` in
`CardinalityElevenDenseFewFives.lean`.

The top, eleven ten-sets, and optional empty set contribute at least
121 + 11·89 − 11 = 1089 to the total score. On eleven points the three
negative ranks that remain after handling singletons and pairs are
three, four, and five, with contributions −23, −19, and −11.

- **No five-set.** All triples have even pairwise intersections, so parity
  bounds their number by eleven. Quartic incidence bounds the number of
  four-sets by floor(C(11,3)/4) = 41. The negative contribution is at most
  23·11 + 19·41 = 1032, so the total is nonnegative.
- **One five-set B.** The parity argument allows at most seventeen triples.
  Charging repeated triples inside four-sets to B allows at most forty-three
  four-sets. Up to thirty-six four-sets the initial credit is enough.
- **Dense quartic branch.** Four-sets not contained in B form a packing:
  any two distinct ones meet in at most two points. Each pair of points
  lies in at most four of these quartics, because their two-point
  remainders are disjoint. Thus each quartic has at most eighteen neighbors
  meeting it in two points. A packing of m quartics forces at least
  m(m−19) ordered pairs with seven- or eight-element union.
- A fixed seven-set contains at most eight of the packed quartics, so it
  receives at most 64 ordered pairs. For an eight-set the first quartic
  determines the second, and at most fourteen are available. With at
  least thirty-eight four-sets, at least thirty-three lie outside B, so
  there are at least eight large union sets and their extra score is at
  least 8·17. If there are exactly thirty-seven four-sets, one such
  union already suffices.

All bounds and the resulting inequality are checked in Lean using only
the standard axioms. The unrestricted eleven-point case is not proved by
this argument.
