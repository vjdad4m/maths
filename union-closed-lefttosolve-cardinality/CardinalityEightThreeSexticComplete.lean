import CardinalityEightThreeSexticCore
import CardinalityEightTwoSexticComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Complete eight-point branch with at most three sextics. -/
theorem cardinalityWeighted_eight_at_most_three_sixes
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hs : (F.filter (fun A => A.card = 6)).card ≤ 3) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  by_cases h2 : (F.filter (fun A => A.card = 6)).card ≤ 2
  · exact cardinalityWeighted_eight_at_most_two_sixes F U htop hU hsub hu hmin h2
  by_cases ht : (F.filter (fun A => A.card = 3)).card ≤ 14
  · exact cardinalityWeighted_eight_at_most_fourteen_triples F U htop hU hsub hu hmin ht
  by_cases he : (F.filter (fun A => A.card = 7)).card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin he
  obtain ⟨D,hD,hd,hT,hQ⟩ := eight_three_sextic_core F U hU hsub hu (by omega) (by omega)
  exact cardinalityWeighted_eight_in_one_core F U D htop hU hD hd hsub hmin hT hQ (by omega)

#print axioms cardinalityWeighted_eight_at_most_three_sixes
end UnionClosedBoundary
