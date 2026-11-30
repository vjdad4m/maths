import CardinalityElevenNoFiveDense
import CardinalityElevenUniqueFiveDense

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- An eleven-point family with every ten-set and at most one five-set
satisfies the cardinality-weighted inequality, by direct counting. -/
theorem cardinalityWeighted_eleven_all_coatoms_at_most_one_five
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (all : (F.filter (fun A => A.card=10)).card=11)
    (few : (F.filter (fun A => A.card=5)).card≤1) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases one : (F.filter (fun A => A.card=5)).card=1
  · exact cardinalityWeighted_eleven_all_coatoms_unique_five F U htop u11 hsub hu all one
  have zero : (F.filter (fun A => A.card=5)).card=0 := by omega
  refine cardinalityWeighted_eleven_all_coatoms_no_five F U htop u11 hsub hu all ?_
  intro A aF a5
  have m : A ∈ F.filter (fun A => A.card=5) := mem_filter.mpr ⟨aF,a5⟩
  rw [card_eq_zero.mp zero] at m
  exact notMem_empty _ m

#print axioms cardinalityWeighted_eleven_all_coatoms_at_most_one_five
end UnionClosedBoundary
