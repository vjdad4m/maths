import CardinalityTenAtMost9
import CardinalityTenStrongDispatch
import CardinalityTenStrongOrbitCert0

namespace UnionClosedBoundary
open Finset FiniteMask
variable {V : Type*} [DecidableEq V]

theorem cardinalityWeighted_exact_ten
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  by_cases few : (F.filter (fun A => A.card=9)).card≤9
  · exact cardinalityWeighted_ten_at_most_9_coatoms F U htop u10 hsub hu few
  have bound := tenCoatoms_card_le F U u10 hsub
  exact cardinalityWeighted_ten_exactly_ten_coatoms F U htop u10 hsub hu (by omega)
    tenStrongOrbitProof0

#print axioms cardinalityWeighted_exact_ten

theorem cardinalityWeighted_ten (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hU : (F.biUnion id).card ≤ 10) :
    ∃ i : V, (∑ A ∈ F.filter (fun A => i ∉ A), (A.card+1)) ≤
      ∑ A ∈ F.filter (fun A => i ∈ A), A.card := by
  classical
  by_cases small : (F.biUnion id).card ≤ 9
  · exact cardinalityWeighted_nine F hne hu small
  have topIn (G : Finset (Finset V)) (sub : G ⊆ F) (gn : G.Nonempty) : G.biUnion id ∈ F := by
    induction G using Finset.induction_on with
    | empty => simp at gn
    | insert A G _ ih =>
      rw [biUnion_insert]
      by_cases e : G.Nonempty
      · exact hu _ (sub (mem_insert_self ..)) _ (ih ((subset_insert ..).trans sub) e)
      · have emptyG := not_nonempty_iff_eq_empty.mp e
        simpa [emptyG] using sub (mem_insert_self A G)
  obtain ⟨A,aF,_⟩ := hne
  exact cardinalityWeighted_exact_ten F (F.biUnion id) (topIn F Subset.rfl ⟨A,aF⟩)
    (by omega) (fun A aF => subset_biUnion_of_mem id aF) hu

#print axioms cardinalityWeighted_ten
end UnionClosedBoundary
