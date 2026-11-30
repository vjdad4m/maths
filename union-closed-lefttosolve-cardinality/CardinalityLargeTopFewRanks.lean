import CardinalityEightDenseSixScore

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If the top has at least nine elements and no proper member has more
than five, the inequality follows by averaging over one largest proper
member. The underlying ground set is otherwise unrestricted. -/
theorem cardinalityWeighted_large_top_small_proper
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : 9 ≤ U.card)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hsmall : ∀ A ∈ F, A ≠ U → A.card ≤ 5) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let R := F.filter (fun A => A ≠ U ∧ A.Nonempty)
  by_cases hr : R.Nonempty
  swap
  · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < U.card by omega)
    apply cardinalityWeighted_toggle F U k htop hk hu
    intro A ha
    obtain ⟨haF,hka⟩ := mem_filter.mp ha
    have hAU : A ≠ U := fun e => hka (e.symm ▸ hk)
    have nem : ¬ A.Nonempty := fun h => hr ⟨A,mem_filter.mpr ⟨haF,hAU,h⟩⟩
    simp [not_nonempty_iff_eq_empty.mp nem]
  obtain ⟨D,hD,hbest⟩ := exists_max_image R Finset.card hr
  obtain ⟨hDF,hDU,hDN⟩ := mem_filter.mp hD
  have hd3 := hmin D hDF hDN
  have hd5 := hsmall D hDF hDU
  have hm (A : Finset V) (ha : A ∈ F) (hne : A ≠ U) : A.card ≤ D.card := by
    by_cases hn : A.Nonempty
    · exact hbest A (mem_filter.mpr ⟨ha,hne,hn⟩)
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have jump (A : Finset V) (ha : A ∈ F) (hn : ¬ A ⊆ D) : A ∪ D = U := by
    by_contra! hh
    have hc := hm _ (hu _ ha _ hDF) hh
    have eq : D = A ∪ D := eq_of_subset_of_card_le subset_union_right hc
    exact hn (eq ▸ subset_union_left)
  let O₄ := F.filter (fun A => A.card = 4 ∧ ¬ A ⊆ D)
  let O₅ := F.filter (fun A => A.card = 5 ∧ ¬ A ⊆ D)
  have outSize (A : Finset V) (ha : A ∈ F) (hne : A ≠ U) (hbad : ¬ A ⊆ D) :
      D.card = 5 ∧ (A.card = 4 ∨ A.card = 5) := by
    have q := card_union_le A D
    rw [jump A ha hbad] at q
    have mm := hm A ha hne
    omega
  have o4 : O₄.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    have prop (X : Finset V) (hx : X ∈ O₄) : X = U \ D := by
      obtain ⟨hxF,hx4,hb⟩ := mem_filter.mp hx
      have eq := jump X hxF hb
      have ca : U \ D ⊆ X := by
        intro x hh
        exact (mem_union.mp (eq.symm ▸ (mem_sdiff.mp hh).1)).resolve_right (mem_sdiff.mp hh).2
      have n := card_sdiff_of_subset (hsub D hDF)
      exact (eq_of_subset_of_card_le ca (by omega)).symm
    exact (prop A ha).trans (prop B hb).symm
  have o5 : O₅.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    by_contra hne
    obtain ⟨haF,ha5,haD⟩ := mem_filter.mp ha
    obtain ⟨hbF,hb5,hbD⟩ := mem_filter.mp hb
    have inn (X : Finset V) (hxF : X ∈ F) (hX : ¬ X ⊆ D) : U \ D ⊆ X := by
      intro x hx
      exact (mem_union.mp (jump X hxF hX |>.symm ▸ (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    have hc := card_le_card (subset_inter (inn A haF haD) (inn B hbF hbD))
    rw [card_sdiff_of_subset (hsub _ hDF)] at hc
    have hi := card_union_add_card_inter A B
    have nub : (A ∪ B).card ≤ 6 := by omega
    have hUneq : A ∪ B ≠ U := fun hx => by rw [hx] at nub; omega
    have w := hm _ (hu A haF B hbF) hUneq
    have eA : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
    have eB : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (eA.trans eB.symm)
  have outside (A : Finset V) (ha : A ∈ F) (hne : A ≠ U) (hbad : ¬ A ⊆ D) :
      A ∈ O₄ ∨ A ∈ O₅ := by
    rcases (outSize A ha hne hbad).2 with h|h
    · exact Or.inl (mem_filter.mpr ⟨ha,h,hbad⟩)
    · exact Or.inr (mem_filter.mpr ⟨ha,h,hbad⟩)
  let W (A : Finset V) : ℤ := ∑ k ∈ D, contribution k A
  have each (A : Finset V) (ha : A ∈ F) :
      (if A = U then (D.card : ℤ)*U.card else 0) +
      (if A = D then (D.card : ℤ)^2 else 0) -
      (if A.card = 0 then (D.card : ℤ) else 0) -
      (if A.card = 4 ∧ ¬ A ⊆ D then 25 else 0) -
      (if A.card = 5 ∧ ¬ A ⊆ D then 30 else 0) ≤ W A := by
    dsimp only [W]
    rw [restricted_contribution]
    by_cases he : A = U
    · subst A
      rw [inter_eq_right.mpr (hsub D hDF)]
      have hUD : U ≠ D := hDU.symm
      simp [hUD,show U.card ≠ 0 by omega,show U.card ≠ 4 by omega,show U.card ≠ 5 by omega]
      ring_nf
      omega
    rw [if_neg he]
    by_cases hh : A = D
    · subst A
      simp [show D.card ≠ 0 by omega]
      ring_nf
      omega
    rw [if_neg hh]
    by_cases hAD : A ⊆ D
    · rw [inter_eq_left.mpr hAD]
      by_cases h0 : A.card = 0
      · simp [h0]
      · have ha3 := hmin A ha (card_pos.mp (by omega))
        have ha5 := hsmall A ha he
        rcases (show A.card = 3 ∨ A.card = 4 ∨ A.card = 5 by omega) with j|j|j <;>
          rw [j] <;> norm_num [hAD] <;> omega
    · obtain ⟨hd,ha4|ha5⟩ := outSize A ha he hAD
      · rw [hd,ha4]
        norm_num [hAD]
      · rw [hd,ha5]
        norm_num [hAD]
  let Z := F.filter (fun A => A.card = 0)
  have z1 : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp ((mem_filter.mp ha).2)).trans (card_eq_zero.mp ((mem_filter.mp hb).2)).symm)
  have topOne : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have dOne : F.filter (fun A => A = D) = {D} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hDF
  have hsum := sum_le_sum each
  simp only [sum_sub_distrib,sum_add_distrib,← sum_filter,topOne,dOne,sum_const,
    nsmul_eq_mul,card_singleton,Int.ofNat_one,one_mul] at hsum
  change (D.card : ℤ)*U.card + (D.card : ℤ)^2 - (Z.card : ℤ)*D.card -
    (O₄.card : ℤ)*25 - (O₅.card : ℤ)*30 ≤ ∑ A ∈ F, W A at hsum
  have pos : (0 : ℤ) ≤ ∑ A ∈ F, W A := by
    have z : (Z.card : ℤ) ≤ 1 := by exact_mod_cast z1
    have a4 : (O₄.card : ℤ) ≤ 1 := by exact_mod_cast o4
    have a5 : (O₅.card : ℤ) ≤ 1 := by exact_mod_cast o5
    have zu : (9 : ℤ) ≤ U.card := by exact_mod_cast hU
    by_cases hd : D.card = 5
    · rw [hd] at hsum
      norm_num at hsum
      omega
    have c4 : O₄.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hf,h4,hout⟩ := mem_filter.mp ha
      have hne : A ≠ U := fun e => by rw [e] at h4; omega
      exact hd (outSize _ hf hne hout).1
    have c5 : O₅.card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hf,h5,hout⟩ := mem_filter.mp ha
      have hne : A ≠ U := fun e => by rw [e] at h5; omega
      exact hd (outSize _ hf hne hout).1
    rw [c4,c5] at hsum
    norm_num at hsum
    rcases (show D.card = 3 ∨ D.card = 4 by omega) with h|h <;> rw [h] at hsum <;> norm_num at hsum <;> omega
  have hlink : (∑ k ∈ D, score F k) = ∑ A ∈ F, W A := by simp only [W,score,sum_comm (s := D)]
  by_contra! hn
  have hneg (k : V) (_ : k ∈ D) : score F k ≤ -1 := by
    have bad : ¬ 0 ≤ score F k := fun h => (not_le_of_gt (hn k)) ((score_nonneg_iff F k).mp h)
    omega
  have hs := sum_le_sum hneg
  rw [hlink,sum_const,nsmul_eq_mul] at hs
  omega

#print axioms cardinalityWeighted_large_top_small_proper
end UnionClosedBoundary
