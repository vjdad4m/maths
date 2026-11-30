# Triple systems without one-point intersections

Let H be a finite family of three-point sets such that no two members
have intersection of size one. There is no restriction on the size of
the ground set, and H need not come from a union-closed family.

For a pair abc, abd sharing two points, any triple is either disjoint
from abcd, contains the pair ab, or equals acd or bcd. If either of
the last two triples occurs, every member meeting abcd is contained
there. Otherwise the triples containing ab form a book; every other
triple is disjoint from the points of that book.

[The Lean classification](CardinalityTripleIntersectionStructure.lean)
uses this to place each member in a separating block: an isolated
triple, a four-point block, or a book whose triples contain a common
two-point core. It also applies to the three-point layer of a family
that contains sets of other sizes.
[A second theorem](CardinalityTripleIntersectionPartition.lean) constructs a pairwise disjoint partition of the entire support, with every triple contained in one block.

[The exact counting and equality result](CardinalityTripleIntersectionExtremal.lean)
says that H has no more members than points in its union. A book has
at most one page per point outside the shared pair. In an equality
case each triple belongs to a complete four-point block, with all
four of its triples present and every other member disjoint from it.
Disjoint complete four-point blocks attain equality.

[A separate product identity](CardinalityDisjointFamilyProduct.lean)
handles the score when a family actually factors across disjoint
supports. A point with nonnegative weighted score and ordinary
membership balance stays a witness after taking a disjoint product.
In particular, a factor with a point common to all its nonempty
members supplies such a witness. Separating the triple layer alone
does not establish a product decomposition of the full family. [Projection closure](CardinalityDisjointProductCriterion.lean)
gives a sufficient condition: if both pieces of every member are
also members, union closure gives the full product.


This is a structural result for arbitrary finite size, not a proof
of the full cardinality-weighted union-closed conjecture. In that
application it constrains the entire triple layer only when no pair
of member triples has one-point intersection.

## Weighted inequality for the generated union-closed family

The [arbitrary-order theorem](CardinalityGeneratedTriplesNoOne.lean)
proves MO-490051's cardinality-weighted inequality for the family of
all unions of any nonempty triple system avoiding one-point
intersections. The empty union is included.

[The generation lemma](CardinalityGeneratedFamilies.lean) shows that
when every generator is contained in one of two disjoint supports,
the generated family actually has the product form. It is not
necessary to assume this for the conclusion. An isolated triple or
book factor has an element in every nonempty member. In a four-point
factor, a maximum-incidence point gives both ordinary and weighted
balance; [the local proof](CardinalityGeneratedThreeLocal.lean) also
accounts for the possible empty and full members. The product score
identity transports the witness back to the entire family.

The theorem does not cover additional generators of other ranks or
triple generators with one-point intersections.
