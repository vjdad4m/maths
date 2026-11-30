import CardinalitySixTwoIntersectingTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

theorem eight_two_intersecting_triples_le_six
    (T : Finset (Finset V)) (D : Finset V) (hD : D.card=8)
    (ht : ∀ A∈T, A⊆D ∧ A.card=3)
    (hi : ∀ A∈T, ∀ B∈T, 2≤(A∩B).card) : T.card≤6 := by
  have h := two_intersecting_triples_bound T D ht hi
  rwa [hD] at h

#print axioms eight_two_intersecting_triples_le_six
end UnionClosedBoundary
