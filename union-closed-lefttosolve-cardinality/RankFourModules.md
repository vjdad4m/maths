# Weighted forcing beyond three generators per block count

These are local sufficient conditions for the cardinality-weighted
union-closed inequality. They do not assume a bound on ambient order,
and they do not settle the unrestricted rank-four case.

## A private core with two paired petals

Let K be a nonempty block, and let the two petals each consist of
two further blocks, all five blocks pairwise disjoint. Every member
must contain each block in full or avoid it. Suppose the family
contains K with each of the two petals, and every member meeting K
contains one of the whole petals. The blocks of a petal are allowed
to occur independently in members avoiding K. Then the inequality
has a witness among the local points.

Weight the four petal representatives equally and ignore the core
representative. In each local trace, a missing-core singleton pays
into its opposite-petal extension; the four such targets are
distinct. In the weighted balance, the empty trace and the eight
possible traces with exactly two petal points pay into the full
trace. There is enough credit at the full trace already with
one point in each block. Conditioning on a block's presence
preserves the moves, so every extra point in a block is paid as well.
See `CardinalityRankFourPairPetals.lean`.

In particular two four-block generators sharing two blocks force a
witness when neither of the shared blocks appears in another
generator. This privacy condition follows if the shared blocks
each occur in at most two generators. There is no such restriction
on the four other blocks or on the sizes of the exterior generators.
See `CardinalityRankFourPrivatePairs.lean`.

## Four generators with a private K4

Make six private blocks for the edges of a complete graph on four
vertices, and four gate blocks, one for each vertex. The four
internal generators contain their own gate and the three private
edges incident to their vertex. Every exterior generator avoids
the six private blocks but may use any gate combination.
There is a weighted witness on these ten blocks for arbitrary
and unequal block sizes and arbitrary exterior order.

The local proof checks exact nonnegative transfers along permitted
unions; it does not enumerate ambient families.
See `CardinalityRankFourPrivateK4.lean` and
`CardinalityTiedRankFourK4Board.lean`.
