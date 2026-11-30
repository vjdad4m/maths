# A parity proof for the ten-point unique-five case

This is a partial result for the [cardinality-weighted union-closed conjecture](https://mathoverflow.net/questions/490051).
Let the ground set have ten points. Assume all ten nine-element subsets
occur and there is exactly one five-element member B. The inequality follows
without an LP certificate.

## The triples

Color a triple **inside** if it is contained in B, and **outside** otherwise.
Two distinct triples can meet in exactly one point only if their union is a
five-set. Then their union is B and both triples are inside. Thus every outside
triple meets every other triple in an even number of points.

Write m for the number of inside triples. Each misses two of the five points
of B. Some point z is missed by d inside triples, where 2m <= 5d. Those d
triples are contained in the same four-set B minus z and hence also have
even pairwise intersections. Together with the outside triples they form an
odd/even-intersection family. Such a family has size at most ten: the map
taking each chosen subfamily to the set of points covered an odd number of
times is injective, because parity of intersection with each original triple
recovers whether it was chosen.

As m <= 10 and 2m <= 5d, one has m - d <= 6. Therefore the total number
of triples is at most 16.

## The quartics and the score

Reusing the previous quartic-incidence bound, the number q of four-sets
satisfies 4q <= C(10,3) + 10 = 130, so q <= 32. The extra ten incidence
slots charge repeated contained triples to the unique five-set they force.

Over all ten points, a three-, four-, or five-set contributes -19, -14,
or -5 respectively to the sum of the weighted scores. The ten nine-sets
contribute 710, the top set contributes 100, and an optional empty set
costs just 10. The other ranks contribute nonnegatively. After the known
singleton/pair reductions, the total score is therefore at least

    710 + 100 - 10 - 19*16 - 14*32 - 5 = 43.

At least one point has nonnegative score. The Lean entry point is
`cardinalityWeighted_ten_all_coatoms_unique_five` in `CardinalityTenUniqueFive.lean`.
The same file also proves the inequality with **at least eight** nine-sets
when there are **no** five-sets, by applying the parity bound to all triples.
The unrestricted conjecture is not proved here.
