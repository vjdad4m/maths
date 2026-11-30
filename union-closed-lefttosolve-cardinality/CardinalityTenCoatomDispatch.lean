import CardinalityFiniteOmissionProofTree
import CardinalityTenNoCoatom

namespace UnionClosedBoundary
open Finset FiniteMask
open NineMask (OmissionShape omissionShapeChoices omissionShapeChoices_complete shapeSize_ge_length)
variable {V : Type*} [DecidableEq V]

theorem tenCoatoms_card_of_encoding {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 10 F U) (hsub : ∀ A∈F, A⊆U) :
    (shapeCoatoms 10 E.shape).toFinset.card = (F.filter (fun A => A.card=9)).card := by
  classical
  have eq : (shapeCoatoms 10 E.shape).toFinset = (F.filter (fun A => A.card=9)).image E.f := by
    have fil : F.filter (fun A => A.card+1=10) = F.filter (fun A => A.card=9) := by
      ext A
      simp only [mem_filter, show ∀ k : Nat, k + 1 = 10 ↔ k = 9 from by intro k; omega]
    ext a
    rw [List.mem_toFinset,E.octic,fil]
  rw [eq,card_image_of_injOn (fun _ a _ b e =>
    E.inj _ (hsub _ (mem_filter.mp a).1) _ (hsub _ (mem_filter.mp b).1) e)]

/-- Transfer any certified class of ten-point omission shapes back to actual families. -/
theorem cardinalityWeighted_ten_of_atlas
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (count : ℕ) (hcount : (F.filter (fun A => A.card=9)).card=count)
    (atlas : ∀ s ∈ omissionShapeChoices 10 10 0,
      (shapeCoatoms 10 s).toFinset.card=count → ShapeUnsat 10 s []) :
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
  exact cardinalityWeighted_shape_proof F U E hsub hu hmin (atlas _ mem hc)

omit [DecidableEq V] in
theorem tenCoatoms_card_le (F : Finset (Finset V)) (U : Finset V)
    (u10 : U.card=10) (hsub : ∀ A∈F, A⊆U) :
    (F.filter (fun A => A.card=9)).card ≤ 10 := by
  classical
  have hb : (F.filter (fun A => A.card=9)) ⊆ U.powersetCard 9 := by
    intro A h
    exact mem_powersetCard.mpr ⟨hsub _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  exact (card_le_card hb).trans (by rw [card_powersetCard,u10]; decide)

#print axioms cardinalityWeighted_ten_of_atlas
end UnionClosedBoundary
