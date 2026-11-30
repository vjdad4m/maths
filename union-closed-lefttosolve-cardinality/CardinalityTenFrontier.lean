import CardinalityTenAtMost9
import CardinalityTenUniqueFive

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On ten points only families containing all ten nine-element sets
and at least two five-element sets remain outside these proofs. -/
theorem cardinalityWeighted_ten_except_all_nines_two_fives
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (outside : ¬ ((F.filter (fun A => A.card=9)).card=10 ∧
      2≤(F.filter (fun A => A.card=5)).card)) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases few : (F.filter (fun A => A.card=9)).card≤9
  · exact cardinalityWeighted_ten_at_most_9_coatoms F U htop u10 hsub hu few
  have cap := tenCoatoms_card_le F U u10 hsub
  have nines : (F.filter (fun A => A.card=9)).card=10 := by omega
  have h5 : (F.filter (fun A => A.card=5)).card≤1 := by
    by_contra! h
    exact outside ⟨nines,by omega⟩
  by_cases one : (F.filter (fun A => A.card=5)).card=1
  · exact cardinalityWeighted_ten_all_coatoms_unique_five F U htop u10 hsub hu nines one
  have empty : (F.filter (fun A => A.card=5)).card=0 := by omega
  refine cardinalityWeighted_ten_no_five_eight_nines F U htop u10 hsub hu (by omega) ?_
  intro A aF a5
  have m : A ∈ F.filter (fun X => X.card=5) := mem_filter.mpr ⟨aF,a5⟩
  rw [card_eq_zero.mp empty] at m
  exact notMem_empty _ m

#print axioms cardinalityWeighted_ten_except_all_nines_two_fives
end UnionClosedBoundary
