# Eleven points: few quintics and large upper layers

The results concern the **cardinality-weighted** union-closed inequality
([MathOverflow 490051](https://mathoverflow.net/questions/490051/)), not the
general arbitrary-weight problem. On a ground set of size 11, sum the
score of each coordinate. A member of size (r) contributes
(r^2-(11-r)(r+1)). The weights in ranks 3 through 11 are
(-23,-19,-11,1,17,37,61,89,121). A singleton or a pair is dealt with
first by the previous exact reductions.

The following are separately checked:

* No five-element member and at least five ten-element members:
  [CardinalityElevenNoFiveFiveCoatoms.lean](CardinalityElevenNoFiveFiveCoatoms.lean).
* Exactly one five-element member and at least eight ten-element members:
  [CardinalityElevenUniqueFiveEightCoatoms.lean](CardinalityElevenUniqueFiveEightCoatoms.lean).
* At most two five-element members and at least ten ten-element members,
  without any restriction on the intersection of the quintics:
  [CardinalityElevenTenCoatomsFewFives.lean](CardinalityElevenTenCoatomsFewFives.lean).

Two observations drive the proof. First, if two distinct quartics of a
packing both lie inside a 7-set and have that union, a fixed first
quartic has at most one partner. A second partner would share the three
points outside the first quartic with the first partner. At rank 8 the
partner is the complement. In a 6-set the complements of the quartics
are disjoint pairs, so there are at most three quartics. Thus a union
at ranks 6, 7, 8 can carry at most 6, 8, 14 ordered quartic pairs
respectively. The upper rank gains are therefore large enough to pay
for additional quartics.

Second, any triple not contained in a quintic has even intersection
with every other triple, unless the two are equal. Intersection one
would produce a quintic as their union. For two fixed quintics, inner
triples and quartics can be paid for by adjoining the opposite quintic
in the disjoint and one-point-overlap cases. In overlaps of size two
through four, a small packing of forbidden pairs suffices: two selected
inner sets in the same pair would produce a third quintic. Each pairing
and its coverage is checked by Lean on a normalized ground set in
[CardinalityElevenInnerFiveCover.lean](CardinalityElevenInnerFiveCover.lean).

The unrestricted eleven-point and arbitrary ground-set cases are not
claimed here.
