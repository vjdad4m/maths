import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- For eight points, a unique six-set through the point outside the unique
seven-set forces its two missing coordinates always to occur together. -/
theorem eight_outside_six_twins (F : Finset (Finset V)) (U C D : Finset V) (x : V)
    (hU : U.card = 8) (hcF : C ∈ F) (_hc : C.card = 7)
    (hdF : D ∈ F) (hd : D.card = 6) (hxC : x ∉ C) (hxD : x ∈ D)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C) :
    (U \ D).card = 2 ∧
      (∀ A ∈ F, A ⊆ D ∨ U \ D ⊆ A) ∧
      ∀ y ∈ U \ D, ∀ z ∈ U \ D, ∀ A ∈ F, (y ∈ A ↔ z ∈ A) := by
  classical
  have hc' : C ⊆ U := hsub C hcF
  have hd' : D ⊆ U := hsub D hdF
  have h2 : (U \ D).card = 2 := by rw [card_sdiff_of_subset hd',hU,hd]
  have hwhole : ∀ A ∈ F, A ⊆ D ∨ U \ D ⊆ A := by
    intro A hA
    by_cases ha : A ⊆ D
    · exact Or.inl ha
    right
    have hunion : A ∪ D ⊆ U := union_subset (hsub A hA) hd'
    have n6 : 6 < (A ∪ D).card := by
      have hlt := card_lt_card (show D ⊂ A ∪ D from ssubset_of_subset_of_ne subset_union_right
        (fun hh => ha (hh ▸ subset_union_left)))
      omega
    have n8 := card_le_card hunion
    rw [hU] at n8
    have h7ne : (A ∪ D).card ≠ 7 := fun h => hxC ((h7 (A ∪ D) (hu A hA D hdF) h) ▸ mem_union_right _ hxD)
    have top : A ∪ D = U := eq_of_subset_of_card_le hunion (by omega)
    intro y hy
    obtain ⟨hyU,hyD⟩ := mem_sdiff.mp hy
    exact (mem_union.mp (top.symm ▸ hyU)).resolve_right hyD
  refine ⟨h2,hwhole,?_⟩
  intro y hy z hz A ha
  rcases hwhole A ha with hAD | hmiss
  · have hyn : y ∉ A := fun h => (mem_sdiff.mp hy).2 (hAD h)
    have hzn : z ∉ A := fun h => (mem_sdiff.mp hz).2 (hAD h)
    simp [hyn,hzn]
  · simp [hmiss hy,hmiss hz]

#print axioms eight_outside_six_twins
end UnionClosedBoundary
