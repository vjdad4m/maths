import CardinalityTenCoatomDispatch
import CardinalityTenTwoCoatom
import CardinalityTenCoatom4Atlas
import CardinalityTenCoatom3Atlas

namespace UnionClosedBoundary
open Finset FiniteMask
variable {V : Type*} [DecidableEq V]

/-- The ten-point bound by dispatching on the number of nine-element members. -/
theorem cardinalityWeighted_ten_at_most_4_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (bound : (F.filter (fun A => A.card=9)).card ≤ 4) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases few : (F.filter (fun A => A.card=9)).card≤2
  · exact cardinalityWeighted_ten_at_most_two_coatoms F U htop u10 hsub hu few
  rcases (show (F.filter (fun A => A.card=9)).card=3 ∨ (F.filter (fun A => A.card=9)).card=4 by omega) with h|h
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 3 h ?_
    intro s m c
    have b : s ∈ tenCoatom3Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom3Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 4 h ?_
    intro s m c
    have b : s ∈ tenCoatom4Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom4Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2

#print axioms cardinalityWeighted_ten_at_most_4_coatoms
end UnionClosedBoundary
