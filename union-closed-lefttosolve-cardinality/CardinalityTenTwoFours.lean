import CardinalityMixedCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Ordered-pair charging at order ten. Mixed-four/five pairs supplement the
equal-five pairs when the family contains one or two four-element members. -/
theorem cardinalityWeighted_ten_at_most_two_four_sets
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 10)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 4)).card ≤ 2) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let D := F.filter (fun A => A.card = 5)
  let T := F.filter (fun A => A.card = 4)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let M := mixedPairs T D
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let mix (A : Finset V) := (M.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let scale : ℤ := if T.card = 0 then 40 else 14
  let cP : ℤ := if T.card = 0 then 3 else 1
  let cM : ℤ := if T.card = 0 then 0 else 10
  let base (A : Finset V) : ℤ :=
    (if A = U then 100 else 0) + (if A.card = 0 then -10 else 0) +
    (if A.card = 4 then -14 else 0) + (if A.card = 5 then -5 else 0)
  let lo (A : Finset V) : ℤ := scale * base A + cP * (cnt A : ℤ) + cM * (mix A : ℤ)
  have dprops (A : Finset V) (hA : A ∈ D) : A ⊆ U ∧ A.card = 5 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have tprops (A : Finset V) (hA : A ∈ T) : A ⊆ U ∧ A.card = 4 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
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
    have ht : T.card ≤ 2 := hT
    have eZero (h : A.card < 6 ∨ A = U) : cnt A = 0 ∧ mix A = 0 :=
      ⟨zeroFiber P pprops A h,zeroFiber M mprops A h⟩
    by_cases ht0 : T.card = 0 <;> simp only [scale,cP,cM,ht0,if_true,if_false]
    all_goals
      rcases (show A.card = 0 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨
        A.card = 7 ∨ A.card = 8 ∨ A.card = 9 ∨ A.card = 10 by omega) with j|j|j|j|j|j|j|j
    all_goals first
      | have e : A.card < 6 ∨ A = U := by
          by_cases h : A.card < 6
          · exact Or.inl h
          · exact Or.inr (he.mpr (by omega))
        rw [(eZero e).1,(eZero e).2,j]
        decide
      | rw [j] at hp hm ⊢
        norm_num [Nat.choose] at hp hm ⊢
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
    rw [sum_add_distrib,sum_add_distrib]
    simp only [← mul_sum,← hp,← hm']
    dsimp only [base]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
    simp only [← sum_filter,one,sum_const,nsmul_eq_mul]
    change 0 ≤ scale * (100 + (Z.card : ℤ) * (-10) + (T.card : ℤ) * (-14) +
      (D.card : ℤ) * (-5)) + cP * P.card + cM * M.card
    have ht : T.card ≤ 2 := hT
    have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
    rcases (show T.card = 0 ∨ T.card = 1 ∨ T.card = 2 by omega) with t|t|t
    · simp [scale,cP,cM,t]
      nlinarith [sq_nonneg (3*(D.card : ℤ) - 103)]
    · rw [t] at hmi
      simp [scale,cP,cM,t]
      nlinarith [sq_nonneg ((D.card : ℤ) - 31)]
    · rw [t] at hmi
      simp [scale,cP,cM,t]
      nlinarith [sq_nonneg ((D.card : ℤ) - 26)]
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

#print axioms cardinalityWeighted_ten_at_most_two_four_sets

end UnionClosedBoundary
