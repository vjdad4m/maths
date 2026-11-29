import CardinalityEightSixNoLarge

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Analytic order-seven bound, independent of the larger finite certificate. -/
theorem cardinalityWeighted_seven_at_most_nine_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 9) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let T := F.filter (fun A => A.card = 3)
  let D := F.filter (fun A => A.card = 4)
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let Z := F.filter (fun A => A.card = 0)
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  have ht9 : T.card ≤ 9 := hT
  have tFacts (A : Finset V) (ha : A ∈ T) : A ⊆ U ∧ A.card = 3 :=
    ⟨hsub A (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hz : Z.card ≤ 1 := card_le_one.mpr (fun A ha B hb =>
    (card_eq_zero.mp (mem_filter.mp ha).2).trans (card_eq_zero.mp (mem_filter.mp hb).2).symm)
  have total : (∑ A ∈ F, w A) ≤ -7 := by
    have hk (k : V) (_ : k ∈ U) : score F k ≤ -1 := by
      have h : score F k < 0 := lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum hk
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have j : (∑ k ∈ U, score F k) ≤ -7 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using j
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have ranks (A : Finset V) (ha : A ∈ F) :
      A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by
    have hle := card_le_card (hsub A ha)
    by_cases hn : A.Nonempty
    · have := hshort A ha hn
      omega
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
  have wEq (A : Finset V) (ha : A ∈ F) :
      w A = (if A = U then 49 else 0) + (if A.card = 0 then -7 else 0) +
      (if A.card = 3 then -7 else 0) + (if A.card = 4 then 1 else 0) +
      (if A.card = 5 then 13 else 0) + (if A.card = 6 then 29 else 0) := by
    have he : A = U ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hU
      · intro e
        exact eq_of_subset_of_card_le (hsub A ha) (by omega)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha),hU]
    simp only [he]
    rcases ranks A ha with r|r|r|r|r|r <;> rw [r] <;> decide
  rw [sum_congr rfl wEq] at total
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at total
  change (1 : ℤ)*49 + (Z.card : ℤ)*(-7) + (T.card : ℤ)*(-7) +
    (D.card : ℤ)*1 + (R.card : ℤ)*13 + (S.card : ℤ)*29 ≤ -7 at total
  have budget : 49 + D.card + 13*R.card + 29*S.card ≤ 7*T.card := by omega
  have hS : S.card = 0 := by omega
  have never6 (A : Finset V) (ha : A ∈ F) : A.card ≠ 6 := by
    intro he
    have hA : A ∈ S := mem_filter.mpr ⟨ha,he⟩
    rw [card_eq_zero.mp hS] at hA
    simp at hA
  have t7 : 7 ≤ T.card := by omega
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    have h6 := never6 _ (hu A (mem_filter.mp ha).1 B (mem_filter.mp hb).1)
    omega
  by_cases r0 : R.card = 0
  · have never5 (A : Finset V) (ha : A ∈ F) : A.card ≠ 5 := by
      intro he
      have hA : A ∈ R := mem_filter.mpr ⟨ha,he⟩
      rw [card_eq_zero.mp r0] at hA
      simp at hA
    obtain ⟨X,hX⟩ := card_pos.mp (show 0 < T.card by omega)
    have hP : 0 < (T.erase X).card := by rw [card_erase_of_mem hX]; omega
    obtain ⟨Y,hY⟩ := card_pos.mp hP
    obtain ⟨hne,hYT⟩ := mem_erase.mp hY
    let B := X ∪ Y
    have hbF : B ∈ F := hu X (mem_filter.mp hX).1 Y (mem_filter.mp hYT).1
    have hb4 : B.card = 4 := (unionRange X hX Y hYT hne.symm).resolve_right (never5 B hbF)
    have there (A : Finset V) (ha : A ∈ T) : A ⊆ B ∨ A = U \ B := by
      have hF := hu A (mem_filter.mp ha).1 B hbF
      have le := card_le_card (hsub _ hF)
      have hA3 := (tFacts A ha).2
      have hlo := card_le_card (subset_union_right (s₁ := A) (s₂ := B))
      have no5 := never5 _ hF
      have no6 := never6 _ hF
      by_cases he : (A ∪ B).card = 4
      · exact Or.inl ((eq_of_subset_of_card_le subset_union_right (by omega) :
          B = A ∪ B).symm ▸ subset_union_left)
      · have ht := eq_of_subset_of_card_le (hsub _ hF) (by omega)
        have hi := card_union_add_card_inter A B
        rw [ht,hU,hA3,hb4] at hi
        have nin : A ∩ B = ∅ := card_eq_zero.mp (by omega)
        right
        apply eq_of_subset_of_card_le
        · intro x hx
          refine mem_sdiff.mpr ⟨(tFacts A ha).1 hx,fun hb => ?_⟩
          have h : x ∈ A ∩ B := mem_inter.mpr ⟨hx,hb⟩
          simp [nin] at h
        · rw [card_sdiff_of_subset (hsub B hbF),hU,hA3,hb4]
    have cov : T ⊆ insert (U \ B) (B.powersetCard 3) := by
      intro A ha
      rcases there A ha with h|h
      · exact mem_insert.mpr (Or.inr (mem_powersetCard.mpr ⟨h,(tFacts A ha).2⟩))
      · exact mem_insert.mpr (Or.inl h)
    have ht := card_le_card cov
    have hk := card_insert_le (s := B.powersetCard 3) (U \ B)
    have hb : (B.powersetCard 3).card = 4 := by rw [card_powersetCard,hb4]; decide
    rw [hb] at hk
    omega
  · have hr1 : R.card = 1 := by omega
    have hd1 : D.card ≤ 1 := by omega
    have htE : T.card = 9 := by omega
    let P := mixedPairs T T
    have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
    rw [hU] at hpL
    norm_num [Nat.choose] at hpL
    have hp : 72 ≤ P.card := by
      change T.card * T.card ≤ P.card + T.card at hpL
      rw [htE] at hpL
      omega
    let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
    have prop (p : Finset V × Finset V) (hp : p ∈ P) :
        p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5) := by
      obtain ⟨hh,hn⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
      exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
    have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
        (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) := by
      have fiber := properPairs_fiber_le T U A 3 (fun X hX => (tFacts X hX).2)
      have inclusion : P.filter (fun p => p.1 ∪ p.2 = A) ⊆
          (properPairs T U).filter (fun p => p.1 ∪ p.2 = A) := by
        intro p hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hn⟩ := mem_filter.mp hp
        have hh := (prop p hp).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,fun e => hn (e ▸ Subset.rfl),?_⟩,he⟩
        intro e
        rw [e,hU] at hh
        omega
      have b := (card_le_card inclusion).trans fiber
      change cnt A ≤ _ at b
      by_cases hA4 : A.card = 4
      · rw [hA4] at b ⊢
        norm_num [Nat.choose] at b ⊢
        exact b
      by_cases hA5 : A.card = 5
      · rw [hA5] at b ⊢
        norm_num [Nat.choose] at b ⊢
        exact b
      have hz' : cnt A = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp'
        obtain ⟨hp',he⟩ := mem_filter.mp hp'
        have hh := (prop p hp').2
        rw [he] at hh
        exact hh.elim hA4 hA5
      rw [hz']
      exact Nat.zero_le _
    have sums := sum_le_sum each
    rw [sum_add_distrib] at sums
    simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
    change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 at sums
    have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
    omega

#print axioms cardinalityWeighted_seven_at_most_nine_triples
end UnionClosedBoundary
