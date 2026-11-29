import CardinalityMixedCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- An eight-element member pays the remaining mixed-charge deficit when
there are exactly three four-element members. -/
theorem cardinalityWeighted_ten_three_four_sets_with_eight
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 10)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 4)).card = 3)
    (h8 : ∃ C ∈ F, (C : Finset V).card = 8) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  obtain ⟨C,hCF,hC8⟩ := h8
  let D := F.filter (fun A => A.card = 5)
  let T := F.filter (fun A => A.card = 4)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let M := mixedPairs T D
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let mix (A : Finset V) := (M.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let small := D.card ≤ 49
  let scale : ℤ := if small then 100 else 1000
  let cP : ℤ := if small then 9 else 78
  let cM : ℤ := if small then 14 else 150
  let base (A : Finset V) : ℤ :=
    (if A = U then 100 else 0) + (if A.card = 0 then -10 else 0) +
    (if A.card = 4 then -14 else 0) + (if A.card = 5 then -5 else 0)
  let bonus : ℤ := if small then 4432 - 90*(D.card : ℤ) else 0
  let lo (A : Finset V) : ℤ := scale * base A + cP * (cnt A : ℤ) +
    cM * (mix A : ℤ) + (if A = C then bonus else 0)
  have dprops (A : Finset V) (hA : A ∈ D) : A ⊆ U ∧ A.card = 5 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have tprops (A : Finset V) (hA : A ∈ T) : A ⊆ U ∧ A.card = 4 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have hqcap (A : Finset V) : cnt A ≤ D.card * (5 : ℕ).choose (10-A.card) := by
    calc
      cnt A ≤ ((mixedPairs D D).filter (fun p => p.1 ∪ p.2 = A)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hh,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hne,_⟩ := mem_filter.mp hh
        obtain ⟨h1,h2⟩ := mem_product.mp hm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,
          fun h => hne (eq_of_subset_of_card_le h (by rw [(dprops _ h2).2,(dprops _ h1).2]))⟩,he⟩
      _ ≤ _ := mixedPairs_fiber_le D D A 5 5
        (fun B hB => (dprops _ hB).2) (fun B hB => (dprops _ hB).2)
  let Good (p : Finset V × Finset V) :=
    p.1 ∪ p.2 ∈ F ∧ 6 ≤ (p.1 ∪ p.2).card ∧ p.1 ∪ p.2 ≠ U
  have pprops (p : Finset V × Finset V) (hp : p ∈ P) : Good p := by
    obtain ⟨hm,hne,hneq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    refine ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1, ?_, hneq⟩
    have hcA := (dprops _ ha).2
    have hcB := (dprops _ hb).2
    by_contra h
    have aa : p.1 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_left (by omega)
    have bb : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (aa.trans bb.symm)
  have mprops (p : Finset V × Finset V) (hp : p ∈ M) : Good p := by
    obtain ⟨hm,hne⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hcA := (tprops _ ha).2
    have hcB := (dprops _ hb).2
    have hj := card_union_add_card_inter p.1 p.2
    refine ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1, ?_, ?_⟩
    · by_contra h
      have bb : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (bb ▸ subset_union_left)
    · intro eq
      rw [eq,hU] at hj
      omega
  have zeroFiber (Q : Finset (Finset V × Finset V)) (hQ : ∀ p ∈ Q, Good p)
      (A : Finset V) (hA : A.card < 6 ∨ A = U) :
      (Q.filter (fun p => p.1 ∪ p.2 = A)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hE⟩ := mem_filter.mp hp
    obtain ⟨_,hL,hneq⟩ := hQ p hp
    rw [hE] at hL hneq
    rcases hA with hA | hA
    · omega
    · exact hneq hA
  have each (A : Finset V) (hA : A ∈ F) : lo A ≤ scale*w A := by
    have hC := card_le_card (hsub A hA)
    rw [hU] at hC
    have hh : A.card = 0 ∨ 4 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hshort A hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    have he : A = U ↔ A.card = 10 := by
      constructor
      · rintro rfl
        exact hU
      · intro h10
        exact eq_of_subset_of_card_le (hsub A hA) (by omega)
    dsimp only [lo,base,w]
    rw [sum_contribution U A (hsub A hA),hU]
    simp only [he]
    have hp := properPairs_fiber_le D U A 5 (fun X hX => (dprops X hX).2)
    have hm := mixedPairs_fiber_le T D A 4 5 (fun X hX => (tprops X hX).2)
      (fun X hX => (dprops X hX).2)
    change cnt A ≤ _ at hp
    change mix A ≤ _ at hm
    have ht : T.card = 3 := hT
    have hpq := hqcap A
    have eZero (h : A.card < 6 ∨ A = U) : cnt A = 0 ∧ mix A = 0 :=
      ⟨zeroFiber P pprops A h,zeroFiber M mprops A h⟩
    have nb (h : A.card ≠ 8) : A ≠ C := fun e => h (e ▸ hC8)
    by_cases ht0 : D.card ≤ 49 <;>
      simp only [scale,cP,cM,bonus,small,ht0,if_true,if_false]
    all_goals
      rcases (show A.card = 0 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨
        A.card = 7 ∨ A.card = 8 ∨ A.card = 9 ∨ A.card = 10 by omega) with j|j|j|j|j|j|j|j
    all_goals first
      | have e : A.card < 6 ∨ A = U := by
          by_cases h : A.card < 6
          · exact Or.inl h
          · exact Or.inr (he.mpr (by omega))
        rw [if_neg (nb (by omega)),(eZero e).1,(eZero e).2,j]
        decide
      | rw [j,ht] at hm
        rw [j] at hp hpq ⊢
        norm_num [Nat.choose] at hp hpq hm ⊢
        by_cases hAC : A = C
        · subst A
          try simp only [if_true]
          omega
        · try simp only [hAC,if_false]
          omega
  have hz : Z.card ≤ 1 := by
    calc
      _ ≤ ({∅} : Finset (Finset V)).card :=
        card_le_card (fun A hA => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp hA).2))
      _ = 1 := card_singleton _
  have hq := properPairs_lower D U 5 hU dprops
  change D.card * D.card ≤ P.card + 2*D.card at hq
  have hqi : (D.card : ℤ) * D.card ≤ (P.card : ℤ) + 2*D.card := by exact_mod_cast hq
  have hm := mixedPairs_lower T D U 4 5 tprops dprops
  rw [hU] at hm
  change T.card*D.card ≤ M.card + T.card*6 at hm
  have hmi : (T.card : ℤ)*D.card ≤ (M.card : ℤ) + (T.card : ℤ)*6 := by exact_mod_cast hm
  have hp : (P.card : ℤ) = ∑ A ∈ F, (cnt A : ℤ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun p : Finset V × Finset V => p.1 ∪ p.2)
      (s := P) (t := F) (fun p hp => (pprops p hp).1))
  have hm' : (M.card : ℤ) = ∑ A ∈ F, (mix A : ℤ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun p : Finset V × Finset V => p.1 ∪ p.2)
      (s := M) (t := F) (fun p hp => (mprops p hp).1))
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have hsumlo : 0 ≤ ∑ A ∈ F, lo A := by
    dsimp only [lo]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp only [← mul_sum,← hp,← hm']
    dsimp only [base]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    have oneC : F.filter (fun A => A = C) = {C} := by
      ext A
      simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
      rintro rfl
      exact hCF
    simp only [← sum_filter,one,oneC,sum_const,nsmul_eq_mul,card_singleton,Nat.cast_one,one_mul]
    change 0 ≤ scale * (100 + (Z.card : ℤ) * (-10) + (T.card : ℤ) * (-14) +
      (D.card : ℤ) * (-5)) + cP * P.card + cM * M.card + bonus
    have ht : T.card = 3 := hT
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    rw [ht] at hmi ⊢
    by_cases hq55 : D.card ≤ 49
    · simp [scale,cP,cM,bonus,small,hq55]
      nlinarith [sq_nonneg (18*(D.card : ℤ) - 566)]
    · simp [scale,cP,cM,bonus,small,hq55]
      have h50 : (50 : ℤ) ≤ D.card := by exact_mod_cast (show 50 ≤ D.card by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h50)
        (show 0 ≤ (D.card : ℤ) - 11 by omega)]
  have hscale : 0 < scale := by
    dsimp [scale]
    split <;> decide
  have htotal : 0 ≤ ∑ A ∈ F, w A := by
    have hh := hsumlo.trans (sum_le_sum each)
    rw [← mul_sum] at hh
    exact nonneg_of_mul_nonneg_right hh hscale
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  by_contra hn
  exact (not_lt_of_ge hsum) (sum_neg
    (fun k _ => lt_of_not_ge (fun hk => hn ⟨k,(score_nonneg_iff F k).1 hk⟩))
    (card_pos.mp (by omega)))

theorem cardinalityWeighted_ten_three_four_sets_of_disjoint
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 10)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 4)).card = 3)
    (A B : Finset V) (ha : A ∈ F) (hb : B ∈ F)
    (hA : A.card = 4) (hB : B.card = 4) (hd : Disjoint A B) :
    ∃ k : V, (∑ X ∈ F.filter (fun X => k ∉ X), (X.card + 1)) ≤
      ∑ X ∈ F.filter (fun X => k ∈ X), X.card := by
  apply cardinalityWeighted_ten_three_four_sets_with_eight F U htop hU hsub hu hshort hT
  exact ⟨A ∪ B, hu A ha B hb, by rw [card_union_of_disjoint hd, hA, hB]⟩

#print axioms cardinalityWeighted_ten_three_four_sets_with_eight
#print axioms cardinalityWeighted_ten_three_four_sets_of_disjoint

end UnionClosedBoundary
