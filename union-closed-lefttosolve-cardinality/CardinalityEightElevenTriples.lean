import CardinalityEightElevenTriplesManySevens
import CardinalityEightOneSevenTwelveTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The weighted inequality on eight used elements with at most eleven triples. -/
theorem cardinalityWeighted_eight_at_most_eleven_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 11) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  by_cases hb : 2 ≤ (F.filter (fun A => A.card = 7)).card
  · exact cardinalityWeighted_eight_eleven_triples_many_sevens F U htop hU hsub hu hmin ht hb
  · exact cardinalityWeighted_eight_one_seven_at_most_twelve_triples F U htop hU hsub hu hmin
      (ht.trans (by decide)) (by omega)

#print axioms cardinalityWeighted_eight_at_most_eleven_triples
end UnionClosedBoundary
