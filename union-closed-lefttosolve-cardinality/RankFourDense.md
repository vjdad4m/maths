# Eight four-element members on six points

Let F be any finite union-closed family. If at least eight distinct
four-element subsets of a six-point set T are members of F, then a
point of T satisfies the cardinality-weighted inequality. There is
no restriction on what other members of F look like. The
[corresponding ordinary half-frequency forcing result](https://arxiv.org/abs/math/0702348)
predates this weighted statement.

In the general version, the six coordinates can be disjoint
nonempty blocks of arbitrary and unequal cardinalities. Every
member must contain or avoid each block as a whole. Eight unions
of four of the six blocks force a witness on a block representative,
with the weighted score using the original set sizes.

## What Lean checks

Take any eight of the required four-sets. Taking their complements
on T gives an eight-edge graph on six labelled vertices. There
are 6,435 choices before relabelling. A finite table supplies a
checked permutation from one of 24 shapes for each choice.
The six-point weighted and ordinary inequalities for each shape
have integer certificates. They express the score as a nonnegative
combination of justified bounds on membership, union closure, and
stability under adding the forced sets. Every row, coefficient,
bound, and branch is checked by Lean without a solver axiom.

The trace transfer applies the local result to every exterior
fiber, irrespective of its size. For blocks with more than one
point, the extra contribution for a block is its additional size
times a local ordinary score conditioned on that block's presence.
Such a conditioned family retains the required stability, so the
same ordinary certificate applies. There is no enumeration of
ambient families or of block sizes.

The two main declarations are in `CardinalityEightFourOnSix.lean`.
The relabelling data and checked tables begin with
`CardinalityRankFourOrbit`; the shape certificates begin with
`CardinalityRankFourCase`.
