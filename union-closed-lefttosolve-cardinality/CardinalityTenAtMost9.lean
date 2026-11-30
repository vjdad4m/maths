import CardinalityTenCoatomDispatch
import CardinalityTenTwoCoatom
import CardinalityTenCoatom9Atlas
import CardinalityTenCoatom8Atlas
import CardinalityTenCoatom7Atlas
import CardinalityTenCoatom6Atlas
import CardinalityTenCoatom5Atlas
import CardinalityTenCoatom4Atlas
import CardinalityTenCoatom3Atlas

namespace UnionClosedBoundary
open Finset FiniteMask
variable {V : Type*} [DecidableEq V]

/-- The ten-point bound by dispatching on the number of nine-element members. -/
theorem cardinalityWeighted_ten_at_most_9_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (bound : (F.filter (fun A => A.card=9)).card ≤ 9) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases few : (F.filter (fun A => A.card=9)).card≤2
  · exact cardinalityWeighted_ten_at_most_two_coatoms F U htop u10 hsub hu few
  rcases (show (F.filter (fun A => A.card=9)).card=3 ∨ (F.filter (fun A => A.card=9)).card=4 ∨ (F.filter (fun A => A.card=9)).card=5 ∨ (F.filter (fun A => A.card=9)).card=6 ∨ (F.filter (fun A => A.card=9)).card=7 ∨ (F.filter (fun A => A.card=9)).card=8 ∨ (F.filter (fun A => A.card=9)).card=9 by omega) with h|h|h|h|h|h|h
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
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 5 h ?_
    intro s m c
    have b : s ∈ tenCoatom5Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom5Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 6 h ?_
    intro s m c
    have b : s ∈ tenCoatom6Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom6Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 7 h ?_
    intro s m c
    have b : s ∈ tenCoatom7Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom7Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 8 h ?_
    intro s m c
    have b : s ∈ tenCoatom8Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom8Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2
  · refine cardinalityWeighted_ten_of_atlas F U htop u10 hsub hu 9 h ?_
    intro s m c
    have b : s ∈ tenCoatom9Boards := List.mem_filter.mpr ⟨m,decide_eq_true c⟩
    have w := List.mem_map.mp (tenCoatom9Atlas_covers s b)
    exact (Classical.choose_spec w).2 ▸ (Classical.choose w).2

#print axioms cardinalityWeighted_ten_at_most_9_coatoms
end UnionClosedBoundary
