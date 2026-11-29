import CardinalityMixedCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Seven triples are harmless when there is exactly one available
seven-set and no six-set: the score forces too few rank-five unions. -/
theorem cardinalityWeighted_eight_seven_triples_no_six
    (F : Finset (Finset V)) (U C : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hcF : C ∈ F) (hc : C.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 7)
    (h6 : ∀ A ∈ F, A.card ≠ 6)
    (h7 : ∀ A ∈ F, A.card = 7 → A = C) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_contra hfail
  let D := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let R := F.filter (fun A => A.card = 5)
  have dprops (A : Finset V) (hA : A ∈ D) : A ⊆ U ∧ A.card = 4 :=
    ⟨hsub A (mem_filter.mp hA).1, (mem_filter.mp hA).2⟩
  have pprops (p : Finset V × Finset V) (hp : p ∈ P) :
      p.1 ∪ p.2 ∈ F ∧ 5 ≤ (p.1 ∪ p.2).card ∧ p.1 ∪ p.2 ≠ U := by
    obtain ⟨hm,hne,hneq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    refine ⟨hu _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1, ?_, hneq⟩
    have hcA := (dprops _ ha).2
    have hcB := (dprops _ hb).2
    by_contra h
    have aa : p.1 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_left (by omega)
    have bb : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (aa.trans bb.symm)
  have zeroCnt (A : Finset V) (hA : A.card < 5 ∨ A = U) : cnt A = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,hE⟩ := mem_filter.mp hp
    obtain ⟨_,hL,hneq⟩ := pprops p hp
    rw [hE] at hL hneq
    rcases hA with hA | hA
    · omega
    · exact hneq hA
  have hqcap (A : Finset V) : cnt A ≤ D.card * (4 : ℕ).choose (8-A.card) := by
    calc
      cnt A ≤ ((mixedPairs D D).filter (fun p => p.1 ∪ p.2 = A)).card := by
        apply card_le_card
        intro p hp
        obtain ⟨hh,he⟩ := mem_filter.mp hp
        obtain ⟨hm,hne,_⟩ := mem_filter.mp hh
        obtain ⟨h1,h2⟩ := mem_product.mp hm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,
          fun h => hne (eq_of_subset_of_card_le h (by rw [(dprops _ h2).2,(dprops _ h1).2]))⟩,he⟩
      _ ≤ _ := mixedPairs_fiber_le D D A 4 4
        (fun B hB => (dprops _ hB).2) (fun B hB => (dprops _ hB).2)
  have each (A : Finset V) (hA : A ∈ F) : cnt A ≤
      (if A.card = 5 then 20 else 0) + (if A = C then 4*D.card else 0) := by
    have hC : A.card ≤ 8 := hU ▸ card_le_card (hsub A hA)
    have hcap := properPairs_fiber_le D U A 4 (fun X hX => (dprops X hX).2)
    change cnt A ≤ _ at hcap
    by_cases hlt : A.card < 5
    · rw [zeroCnt A (Or.inl hlt)]
      omega
    have no6 := h6 A hA
    rcases (show A.card = 5 ∨ A.card = 7 ∨ A.card = 8 by omega) with j|j|j
    · rw [j] at hcap ⊢
      norm_num [Nat.choose] at hcap ⊢
      omega
    · have ee := h7 A hA j
      have hh := hqcap A
      rw [j] at hh ⊢
      norm_num [ee,Nat.choose] at hh ⊢
      omega
    · rw [zeroCnt A (Or.inr (eq_of_subset_of_card_le (hsub A hA) (by omega)))]
      omega
  have hz : Z.card ≤ 1 := by
    calc
      _ ≤ ({∅} : Finset (Finset V)).card :=
        card_le_card (fun A hA => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp hA).2))
      _ = 1 := card_singleton _
  have hq := properPairs_lower D U 4 hU dprops
  change D.card * D.card ≤ P.card + 2*D.card at hq
  have hqi : (D.card : ℤ) * D.card ≤ (P.card : ℤ) + 2*D.card := by exact_mod_cast hq
  have hp : (P.card : ℤ) = ∑ A ∈ F, (cnt A : ℤ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (f := fun p : Finset V × Finset V => p.1 ∪ p.2)
      (s := P) (t := F) (fun p hp => (pprops p hp).1))
  have one : F.filter (fun A => A = U) = {U} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact htop
  have oneC : F.filter (fun A => A = C) = {C} := by
    ext A
    simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
    rintro rfl
    exact hcF
  have pc : (P.card : ℤ) ≤ 20*(R.card : ℤ) + 4*(D.card : ℤ) := by
    have work := sum_le_sum each
    rw [sum_add_distrib] at work
    simp only [← sum_filter,oneC,sum_const,nsmul_eq_mul,card_singleton] at work
    have hh : (P.card : ℤ) ≤ (R.card : ℤ)*20 + 4*(D.card : ℤ) := by
      rw [hp]
      have ww : (∑ A ∈ F, cnt A) ≤ R.card*20 + 4*D.card := by simpa [R] using work
      exact_mod_cast ww
    linarith
  have hscore : (∑ A ∈ F, w A) ≤ -8 := by
    have kn (k : V) (hk : k ∈ U) : score F k ≤ -1 := by
      have hh : score F k < 0 :=
        lt_of_not_ge (fun hh => hfail ⟨k,(score_nonneg_iff F k).1 hh⟩)
      omega
    have hh := sum_le_sum kn
    simp only [sum_const,nsmul_eq_mul,hU] at hh
    have kj : (∑ k ∈ U, score F k) ≤ -8 := by omega
    simpa only [score,sum_comm (s := U) (t := F)] using kj
  have wEq (A : Finset V) (hA : A ∈ F) :
      w A = (if A = U then 64 else 0) + (if A.card = 0 then -8 else 0) +
      (if A.card = 3 then -11 else 0) + (if A.card = 4 then -4 else 0) +
      (if A.card = 5 then 7 else 0) + (if A = C then 41 else 0) := by
    have hC : A.card ≤ 8 := hU ▸ card_le_card (hsub A hA)
    have hh : A.card = 0 ∨ 3 ≤ A.card := by
      by_cases hn : A.Nonempty
      · exact Or.inr (hshort A hA hn)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn))
    have he : A = U ↔ A.card = 8 := by
      constructor
      · rintro rfl
        exact hU
      · intro hc
        exact eq_of_subset_of_card_le (hsub A hA) (by omega)
    have h7e : A = C ↔ A.card = 7 := by
      constructor
      · rintro rfl
        exact hc
      · exact h7 A hA
    dsimp [w]
    rw [sum_contribution U A (hsub A hA),hU]
    simp only [he,h7e]
    have no6 := h6 A hA
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 7 ∨ A.card = 8 by omega) with j|j|j|j|j|j <;> rw [j] <;> decide
  have wSum := sum_congr rfl wEq
  rw [wSum] at hscore
  simp only [sum_add_distrib,← sum_filter,one,oneC,sum_const,nsmul_eq_mul] at hscore
  change (1 : ℤ)*64 + (Z.card : ℤ)*(-8) + (T.card : ℤ)*(-11) +
    (D.card : ℤ)*(-4) + (R.card : ℤ)*7 + (1 : ℤ)*41 ≤ -8 at hscore
  have ht : (T.card : ℤ) ≤ 7 := by exact_mod_cast hT
  have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
  nlinarith [sq_nonneg (14*(D.card : ℤ)-122)]

#print axioms cardinalityWeighted_eight_seven_triples_no_six

end UnionClosedBoundary

