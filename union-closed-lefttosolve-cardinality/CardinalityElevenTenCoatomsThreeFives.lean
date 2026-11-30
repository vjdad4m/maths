import CardinalityElevenTenCoatomsFewFives
import CardinalityElevenThreeFivesTenCoatoms

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- At least ten ten-element members and at most three five-element
members suffice on eleven points. -/
theorem cardinalityWeighted_eleven_ten_coatoms_at_most_three_fives
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (many : 10≤(F.filter (fun A => A.card=10)).card)
    (few : (F.filter (fun A => A.card=5)).card≤3) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases e : (F.filter (fun A => A.card=5)).card≤2
  · exact cardinalityWeighted_eleven_ten_coatoms_at_most_two_fives F U htop u11 hsub hu many e
  · have h : (F.filter (fun A => A.card=5)).card=3 := by omega
    obtain ⟨A,B,C,ab,ac,bc,eq⟩ := card_eq_three.mp h
    exact cardinalityWeighted_eleven_ten_coatoms_three_fives F U A B C htop u11 hsub hu many eq ab ac bc

#print axioms cardinalityWeighted_eleven_ten_coatoms_at_most_three_fives
end UnionClosedBoundary
