import CardinalityEightNoOutsideSmall

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem sum_cost_insert_le (A : Finset V) (J : Finset (Finset V)) :
    (∑ B ∈ insert A J, ((B.card : ℤ) + 1)) ≤
      (A.card : ℤ) + 1 + ∑ B ∈ J, ((B.card : ℤ) + 1) := by
  classical
  by_cases h : A ∈ J
  · rw [insert_eq_of_mem h]
    omega
  · rw [sum_insert h]

/-- The unique outside quintic slice also closes with no outside triples. -/
theorem cardinalityWeighted_eight_unique_outside_quintic_without_triple
    (F : Finset (Finset V)) (U C D : Finset V) (x : V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hdF : D ∈ F) (hd : D.card = 5)
    (hxU : x ∈ U) (hxC : x ∉ C) (hxD : x ∈ D)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hout : ∀ A ∈ F, x ∈ A → A ≠ U → A.card ≤ 5)
    (huniq : ∀ A ∈ F, x ∈ A → A.card = 5 → A = D)
    (htriple : ∀ A ∈ F, x ∈ A → A.card ≠ 3) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let W := D.erase x
  let E := insert x (U \ D)
  have hDsub := hsub D hdF
  have hW : W.card = 4 := by rw [card_erase_of_mem hxD,hd]
  have hE : E.card = 4 := by
    rw [card_insert_of_notMem (by simp [hxD]),card_sdiff_of_subset hDsub,hU,hd]
  have hC : C = U.erase x := by
    apply eq_of_subset_of_card_le
    · intro y hy
      exact mem_erase.mpr ⟨fun e => hxC (e ▸ hy),hsub C hcF hy⟩
    · rw [card_erase_of_mem hxU,hU,hc]
  have outside (A : Finset V) (hA : A ∈ F) (hx : x ∈ A) (hAU : A ≠ U) :
      A ⊆ D ∨ A = E := by
    have hA5 := hout A hA hx hAU
    by_cases hAD : A ∪ D = U
    · have cInter := card_union_add_card_inter A D
      rw [hAD,hU,hd] at cInter
      have hxI : 0 < (A ∩ D).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxD⟩⟩
      have hn5 : A.card ≠ 5 := by
        intro ee
        have hEq := huniq A hA hx ee
        subst A
        rw [union_self] at hAD
        exact hAU hAD
      have hA4 : A.card = 4 := by omega
      have hEA : E ⊆ A := by
        intro y hy
        rcases mem_insert.mp hy with he | he
        · exact he.symm ▸ hx
        · have hyu : y ∈ A ∪ D := hAD.symm ▸ (mem_sdiff.mp he).1
          exact (mem_union.mp hyu).resolve_right (mem_sdiff.mp he).2
      exact Or.inr (eq_of_subset_of_card_le hEA (by rw [hA4,hE])).symm
    · have h5 := hout (A ∪ D) (hu A hA D hdF) (mem_union_left _ hx) hAD
      have heq : D = A ∪ D := eq_of_subset_of_card_le subset_union_right (by omega)
      exact Or.inl (heq ▸ subset_union_left)
  have cands : (∃ Q ∈ F, x ∈ Q ∧ Q.card = 4 ∧ Q ⊆ D) ∨ E ∈ F ∨
      (∀ A ∈ F, x ∈ A → A ≠ U → A.card = 5) := by
    by_cases hQ : ∃ Q ∈ F, x ∈ Q ∧ Q.card = 4 ∧ Q ⊆ D
    · exact Or.inl hQ
    by_cases hEf : E ∈ F
    · exact Or.inr (Or.inl hEf)
    refine Or.inr (Or.inr ?_)
    intro A ha hax hn
    have hminA := hmin A ha ⟨x,hax⟩
    have hmaxA := hout A ha hax hn
    have hn3 := htriple A ha hax
    rcases outside A ha hax hn with hsub | he
    · by_contra hA5
      have hA4 : A.card = 4 := by omega
      exact hQ ⟨A,ha,hax,hA4,hsub⟩
    · exact (hEf (he ▸ ha)).elim
  let K := U \ D
  have hK : K.card = 3 := by rw [card_sdiff_of_subset hDsub,hU,hd]
  rw [← or_assoc] at cands
  rcases cands with choices | hall
  swap
  · exact cardinalityWeighted_eight_no_small_outside F U C x htop hU hcF hc hxU hxC hsub hu hall
  obtain ⟨v,hvW,hcond⟩ :
      ∃ v ∈ W, (∃ Q ∈ F, x ∈ Q ∧ Q.card = 4 ∧ Q ⊆ D ∧ v ∉ Q) ∨ E ∈ F := by
    rcases choices with ⟨Q,hQ,hQx,hQ4,hQD⟩ | hEf
    · have hDq : (D \ Q).card = 1 := by rw [card_sdiff_of_subset hQD,hd,hQ4]
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (D \ Q).card)
      obtain ⟨hvD,hvQ⟩ := mem_sdiff.mp hv
      exact ⟨v,mem_erase.mpr ⟨fun e => hvQ (e ▸ hQx),hvD⟩,Or.inl ⟨Q,hQ,hQx,hQ4,hQD,hvQ⟩⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < W.card)
      exact ⟨v,hv,Or.inr hEf⟩
  obtain ⟨hvx,hvD⟩ := mem_erase.mp hvW
  have hvU := hDsub hvD
  have hvC : v ∈ C := hC.symm ▸ mem_erase.mpr ⟨hvx,hvU⟩
  have hvE : v ∉ E := by simp [E,hvx,hvD]
  let L := W.erase v
  let M := D.erase v
  have hL : L.card = 3 := by rw [card_erase_of_mem hvW,hW]
  have hM : M.card = 4 := by rw [card_erase_of_mem hvD,hd]
  have mids : ∀ A ∈ F, v ∉ A → A ∈ ({∅,L,M,E,K} : Finset (Finset V)) := by
    intro A ha hva
    have hAU : A ≠ U := fun e => hva (e.symm ▸ hvU)
    by_cases hx : x ∈ A
    · rcases outside A ha hx hAU with hAD | he
      · have hAmin := hmin A ha ⟨x,hx⟩
        have hA3 := htriple A ha hx
        have hAM : A ⊆ M := fun y hy => mem_erase.mpr ⟨fun e => hva (e ▸ hy),hAD hy⟩
        have hEq := eq_of_subset_of_card_le hAM (by omega : M.card ≤ A.card)
        simp [hEq]
      · simp [he]
    · by_cases hA0 : A = ∅
      · simp [hA0]
      have hAc := hmin A ha (nonempty_iff_ne_empty.mpr hA0)
      by_cases hAD : A ⊆ D
      · have hAL : A ⊆ L := by
          intro y hy
          exact mem_erase.mpr ⟨fun e => hva (e ▸ hy),
            mem_erase.mpr ⟨fun e => hx (e ▸ hy),hAD hy⟩⟩
        have he := eq_of_subset_of_card_le hAL (by omega : L.card ≤ A.card)
        simp [he]
      rcases hcond with ⟨Q,hQ,hQx,hQ4,hQD,hvQ⟩ | hEf
      · have hn : A ∪ Q ≠ U := fun h => (mem_union.mp (h.symm ▸ hvU)).elim hva hvQ
        rcases outside _ (hu A ha Q hQ) (mem_union_right _ hQx) hn with hs | he
        · exact (hAD (subset_union_left.trans hs)).elim
        · have hQE : Q ⊆ E := he ▸ subset_union_right
          have hQone : Q ⊆ ({x} : Finset V) := by
            intro y hy
            rcases mem_insert.mp (hQE hy) with hyx | hyK
            · exact mem_singleton.mpr hyx
            · exact False.elim ((mem_sdiff.mp hyK).2 (hQD hy))
          have hl := card_le_card hQone
          rw [hQ4,card_singleton] at hl
          omega
      · have hxE : x ∈ E := mem_insert_self _ _
        have hn : A ∪ E ≠ U := fun h => (mem_union.mp (h.symm ▸ hvU)).elim hva hvE
        rcases outside _ (hu A ha E hEf) (mem_union_right _ hxE) hn with hs | he
        · exact (hAD (subset_union_left.trans hs)).elim
        · have hAE : A ⊆ E := he ▸ subset_union_left
          have hAK : A ⊆ K := by
            intro y hy
            exact (mem_insert.mp (hAE hy)).resolve_left (fun e => hx (e ▸ hy))
          have hh := eq_of_subset_of_card_le hAK (by omega : K.card ≤ A.card)
          simp [hh]
  refine ⟨v,?_⟩
  have hbad : F.filter (fun A => v ∉ A) ⊆ ({∅,L,M,E,K} : Finset (Finset V)) := by
    intro A h
    exact mids A (mem_filter.mp h).1 (mem_filter.mp h).2
  have l0 := sum_cost_insert_le (∅ : Finset V) {L,M,E,K}
  have l1 := sum_cost_insert_le L {M,E,K}
  have l2 := sum_cost_insert_le M {E,K}
  have l3 := sum_cost_insert_le E {K}
  have hj : (∑ A ∈ ({∅,L,M,E,K} : Finset (Finset V)), ((A.card : ℤ) + 1)) ≤ 19 := by
    simp only [card_empty,Int.natCast_zero] at l0
    simp only [hL] at l1
    simp only [hM] at l2
    simp only [hE,sum_singleton,hK] at l3
    omega
  have hleft : (∑ A ∈ F.filter (fun A => v ∉ A), (A.card + 1)) ≤ 19 := by
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg hbad (fun A _ _ => by positivity :
        ∀ A ∈ ({∅,L,M,E,K} : Finset (Finset V)), A ∉ F.filter (fun A => v ∉ A) →
        0 ≤ (A.card : ℤ) + 1)).trans hj
  have hUC : U ≠ C := fun h => by rw [h,hc] at hU; omega
  have hUD : U ≠ D := fun h => by rw [h,hd] at hU; omega
  have hCD : C ≠ D := fun h => by rw [h,hd] at hc; omega
  have hpos : ({U,C,D} : Finset (Finset V)) ⊆ F.filter (fun A => v ∈ A) := by
    intro A h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨htop,hvU⟩
    · exact mem_filter.mpr ⟨hcF,hvC⟩
    · exact mem_filter.mpr ⟨hdF,hvD⟩
  have hright : 20 ≤ ∑ A ∈ F.filter (fun A => v ∈ A), A.card := by
    calc
      _ = ∑ A ∈ ({U,C,D} : Finset (Finset V)), A.card := by simp [hUC,hUD,hCD,hU,hc,hd]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hpos (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms cardinalityWeighted_eight_unique_outside_quintic_without_triple
end UnionClosedBoundary
