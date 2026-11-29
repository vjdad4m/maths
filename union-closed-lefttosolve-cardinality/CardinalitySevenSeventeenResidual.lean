import CardinalitySevenAnchor
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A rank-count bound for the remaining seven-element families:
a failure with at most 17 triples must have one six-set, no five-set,
and at least 13 triples. -/
theorem cardinalityWeighted_seven_seventeen_residual
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 17)
    (hres : (F.filter (fun A => A.card = 6)).card = 1 →
      (F.filter (fun A => A.card = 5)).card = 0 →
      13 ≤ (F.filter (fun A => A.card = 3)).card → False) :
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
  have ht17 : T.card ≤ 17 := hT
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
  by_cases hz6 : ∀ A ∈ F, A.card ≠ 6
  · exact hfail (cardinalityWeighted_seven_no_six F U htop hU hsub hu hshort hz6)
  have s1 : 1 ≤ S.card := by
    by_contra hh
    have he : S = ∅ := card_eq_zero.mp (by omega)
    apply hz6
    intro A ha he6
    have mem : A ∈ S := mem_filter.mpr ⟨ha,he6⟩
    simp [he] at mem
  have unionRange (A : Finset V) (ha : A ∈ T) (B : Finset V) (hb : B ∈ T) (hne : A ≠ B) :
      (A ∪ B).card = 4 ∨ (A ∪ B).card = 5 ∨ (A ∪ B).card = 6 := by
    have ha3 := (tFacts A ha).2
    have hb3 := (tFacts B hb).2
    have hgt := card_union_gt_of_same_card A B (ha3.trans hb3.symm) hne
    have hJ := card_union_add_card_inter A B
    omega
  let P := mixedPairs T T
  have hpL := mixedPairs_lower T T U 3 3 tFacts tFacts
  rw [hU] at hpL
  norm_num [Nat.choose] at hpL
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  have prop (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ ((p.1 ∪ p.2).card = 4 ∨ (p.1 ∪ p.2).card = 5 ∨ (p.1 ∪ p.2).card = 6) := by
    obtain ⟨hh,hn⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hh
    have hne : p.1 ≠ p.2 := fun e => hn (e ▸ Subset.rfl)
    exact ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,unionRange _ ha _ hb hne⟩
  have each (A : Finset V) (_ : A ∈ F) : cnt A ≤
      (if A.card = 4 then 12 else 0) + (if A.card = 5 then 30 else 0) + (if A.card = 6 then 20 else 0) := by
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
    by_cases hA6 : A.card = 6
    · rw [hA6] at b ⊢
      norm_num [Nat.choose] at b ⊢
      exact b
    have hz' : cnt A = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp'
      obtain ⟨hp',he⟩ := mem_filter.mp hp'
      have hh := (prop p hp').2
      rw [he] at hh
      exact hh.elim hA4 (fun h => h.elim hA5 hA6)
    rw [hz']
    exact Nat.zero_le _
  have sums := sum_le_sum each
  rw [sum_add_distrib,sum_add_distrib] at sums
  simp only [← sum_filter,sum_const,nsmul_eq_mul] at sums
  change (∑ A ∈ F, cnt A) ≤ D.card*12 + R.card*30 + S.card*20 at sums
  have eq : P.card = ∑ A ∈ F, cnt A := card_eq_sum_card_fiberwise (fun p hp => (prop p hp).1)
  rw [← eq] at sums
  have pp : T.card*T.card ≤ D.card*12 + R.card*30 + S.card*20 + T.card :=
    hpL.trans (Nat.add_le_add_right sums _)
  have bI : (49 : ℤ) + (D.card : ℤ) + 13*(R.card : ℤ) + 29*(S.card : ℤ) ≤
    7*(T.card : ℤ) := by exact_mod_cast budget
  have pI : (T.card : ℤ)*(T.card : ℤ) ≤ (D.card : ℤ)*12 + (R.card : ℤ)*30 +
      (S.card : ℤ)*20 + (T.card : ℤ) := by exact_mod_cast pp
  have strong : (T.card : ℤ)*(T.card : ℤ) + 588 + 126*(R.card : ℤ) + 328*(S.card : ℤ) ≤
      85*(T.card : ℤ) := by nlinarith only [bI,pI]
  have t : (T.card : ℤ) ≤ 17 := by exact_mod_cast ht17
  have nnR : 0 ≤ (R.card : ℤ) := by positivity
  have sI : (1 : ℤ) ≤ S.card := by exact_mod_cast s1
  have p17 := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ (68 : ℤ) - T.card by omega)
  have eqS : S.card = 1 := by
    by_contra nn
    have ss : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    nlinarith only [strong,p17,ss,nnR]
  have r1 : R.card ≤ 1 := by
    by_contra nn
    have rr : (2 : ℤ) ≤ R.card := by exact_mod_cast (show 2 ≤ R.card by omega)
    nlinarith only [strong,p17,sI,rr]
  obtain ⟨C,hSC⟩ := card_eq_one.mp eqS
  have hcS : C ∈ S := by simp [hSC]
  have hc6 := (mem_filter.mp hcS).2
  by_cases hr : R.card = 0
  · apply hres eqS hr
    by_contra h
    change ¬ 13 ≤ T.card at h
    have ht12 : (T.card : ℤ) ≤ 12 := by exact_mod_cast (show T.card ≤ 12 by omega)
    have h12 := mul_nonneg (sub_nonneg.mpr ht12) (show 0 ≤ (73 : ℤ) - T.card by omega)
    nlinarith only [strong,h12,sI,nnR]
  have er : R.card = 1 := by omega
  have rI : (1 : ℤ) ≤ R.card := by exact_mod_cast (show 1 ≤ R.card by omega)
  have t15 : 15 ≤ T.card := by
    by_contra h
    have ht14 : (T.card : ℤ) ≤ 14 := by exact_mod_cast (show T.card ≤ 14 by omega)
    have h14 := mul_nonneg (sub_nonneg.mpr ht14) (show 0 ≤ (71 : ℤ) - T.card by omega)
    nlinarith only [strong,h14,sI,rI]
  obtain ⟨B,hRB⟩ := card_eq_one.mp er
  have hbR : B ∈ R := by simp [hRB]
  have hb5 := (mem_filter.mp hbR).2
  have out : ∃ A ∈ T, ¬ A ⊆ B := by
    by_contra h
    have hcov : T ⊆ B.powersetCard 3 := fun A ha => mem_powersetCard.mpr
      ⟨by by_contra hn; exact h ⟨A,ha,hn⟩,(tFacts A ha).2⟩
    have hcap := card_le_card hcov
    have hh : (B.powersetCard 3).card = 10 := by rw [card_powersetCard,hb5]; decide
    omega
  obtain ⟨A,ha,haB⟩ := out
  have hh := tripleFamily_anchor_bound T U A C ha hc6 tFacts (by
    intro X hx hne
    have hf := hu A (mem_filter.mp ha).1 X (mem_filter.mp hx).1
    rcases unionRange A ha X hx hne.symm with h|h|h
    · exact Or.inl h
    · have hR : A ∪ X ∈ R := mem_filter.mpr ⟨hf,h⟩
      rw [hRB,mem_singleton] at hR
      exact (haB (hR ▸ subset_union_left)).elim
    · have hS : A ∪ X ∈ S := mem_filter.mpr ⟨hf,h⟩
      exact Or.inr (by simpa [hSC] using hS))
  rw [hU] at hh
  by_cases hAC : A ⊆ C <;> simp [hAC] at hh <;> omega

#print axioms cardinalityWeighted_seven_seventeen_residual
end UnionClosedBoundary
