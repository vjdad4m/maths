import CardinalityTenCoatomDispatch
import CardinalityFiniteStrongProofTree

namespace UnionClosedBoundary
open Finset FiniteMask
open NineMask (OmissionShape omissionShapeChoices omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

/-- Transfer any certified class of ten-point omission shapes back to actual families. -/
theorem cardinalityWeighted_ten_of_strong_atlas
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (count : ℕ) (hcount : (F.filter (fun A => A.card=9)).card=count)
    (atlas : ∀ s ∈ omissionShapeChoices 10 10 0,
      (shapeCoatoms 10 s).toFinset.card=count → StrongShapeUnsat 10 s []) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  obtain ⟨E⟩ := encode_finite_omission_shape 10 (by decide) F U htop u10 hsub hu
  have len : E.shape.length≤10 := (shapeSize_ge_length _ E.pos).trans_eq E.size
  have mem := omissionShapeChoices_complete E.shape 10 10 0 E.size len E.pos E.order (by simp)
  have hc := (tenCoatoms_card_of_encoding E hsub).trans hcount
  exact cardinalityWeighted_strong_shape_proof F U E hsub hu hmin (atlas _ mem hc)


def tenAllCoatomShape : OmissionShape := List.replicate 10 (1,0)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem allCoatoms_shape (s : OmissionShape) (hs : s∈omissionShapeChoices 10 10 0)
    (h : (shapeCoatoms 10 s).toFinset.card = 10) : s=tenAllCoatomShape := by
  have v : ∀ q∈omissionShapeChoices 10 10 0,
      (shapeCoatoms 10 q).toFinset.card = 10 → q=tenAllCoatomShape := by decide +kernel
  exact v s hs h

theorem cardinalityWeighted_ten_exactly_ten_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hcount : (F.filter (fun A => A.card=9)).card=10)
    (cert : StrongShapeUnsat 10 tenAllCoatomShape []) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  refine cardinalityWeighted_ten_of_strong_atlas F U htop u10 hsub hu _ hcount ?_
  intro s hs h
  rw [allCoatoms_shape s hs h]
  exact cert

#print axioms cardinalityWeighted_ten_exactly_ten_coatoms
end UnionClosedBoundary
