import CardinalityPairCharge
import Mathlib.Tactic.Linarith

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With at most six triples and no seven-set, a hypothetical failure
has one of three coarse rank profiles, by ordered-pair and score budgets. -/
theorem cardinalityWeighted_eight_six_triples_remaining
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 6)
    (h7 : ∀ A ∈ F, A.card ≠ 7)
    (hfail : ¬ (∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card)) :
    let q := (F.filter (fun A => A.card = 4)).card
    let r := (F.filter (fun A => A.card = 5)).card
    let t := (F.filter (fun A => A.card = 6)).card
    (t = 0 ∨
      (t = 1 ∧ 5 ≤ q ∧ r ≤ 5 ∧ (q ≤ 6 → r = 0) ∧
        (q > 6 → (if r = 0 then 3 else r.choose 2 + (6-r)) < q)) ∨
      (2 ≤ t ∧ t ≤ 3 ∧ 11 ≤ q ∧ r ≤ 3)) := by
  classical
  let D := F.filter (fun A => A.card = 4)
  let T := F.filter (fun A => A.card = 3)
  let Z := F.filter (fun A => A.card = 0)
  let P := properPairs D U
  let cnt (A : Finset V) := (P.filter (fun p => p.1 ∪ p.2 = A)).card
  let w (A : Finset V) : ℤ := ∑ k ∈ U, contribution k A
  let R := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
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
  have each (A : Finset V) (hA : A ∈ F) : cnt A ≤
      (if A.card = 5 then 20 else 0) + (if A.card = 6 then 90 else 0) := by
    have hC : A.card ≤ 8 := hU ▸ card_le_card (hsub A hA)
    have hcap := properPairs_fiber_le D U A 4 (fun X hX => (dprops X hX).2)
    change cnt A ≤ _ at hcap
    by_cases hlt : A.card < 5
    · rw [zeroCnt A (Or.inl hlt)]
      omega
    rcases (show A.card = 5 ∨ A.card = 6 ∨ A.card = 8 by have := h7 A hA; omega) with j|j|j
    · rw [j] at hcap ⊢
      exact hcap
    · rw [j] at hcap ⊢
      exact hcap
    · rw [zeroCnt A (Or.inr (eq_of_subset_of_card_le (hsub A hA) (by omega))),j]
      decide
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
  have pc : (P.card : ℤ) ≤ 20*(R.card : ℤ) + 90*(S.card : ℤ) := by
    have work := sum_le_sum each
    rw [sum_add_distrib] at work
    simp only [← sum_filter,sum_const,nsmul_eq_mul] at work
    have hh : (P.card : ℤ) ≤ (R.card : ℤ)*20 + (S.card : ℤ)*90 := by
      rw [hp]
      exact_mod_cast work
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
      (if A.card = 5 then 7 else 0) + (if A.card = 6 then 22 else 0) := by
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
    dsimp [w]
    rw [sum_contribution U A (hsub A hA),hU]
    simp only [he]
    rcases (show A.card = 0 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨
      A.card = 6 ∨ A.card = 8 by have := h7 A hA; omega) with j|j|j|j|j|j <;> rw [j] <;> decide
  have wSum := sum_congr rfl wEq
  rw [wSum] at hscore
  simp only [sum_add_distrib,← sum_filter,one,sum_const,nsmul_eq_mul] at hscore
  change (1 : ℤ)*64 + (Z.card : ℤ)*(-8) + (T.card : ℤ)*(-11) +
    (D.card : ℤ)*(-4) + (R.card : ℤ)*7 + (S.card : ℤ)*22 ≤ -8 at hscore
  have ht : (T.card : ℤ) ≤ 6 := by exact_mod_cast hT
  have hzi : (Z.card : ℤ) ≤ 1 := by exact_mod_cast hz
  have budget : (-2 : ℤ) + 7*(R.card : ℤ) + 22*(S.card : ℤ) ≤ 4*(D.card : ℤ) := by linarith
  have rnn : (0 : ℤ) ≤ (R.card : ℤ) := by positivity
  have pairs : (D.card : ℤ) * (D.card : ℤ) ≤
    20*(R.card : ℤ) + 90*(S.card : ℤ) + 2*(D.card : ℤ) := by linarith
  have hq18 : D.card ≤ 18 := by
    by_contra h
    have hx : (19 : ℤ) ≤ D.card := by exact_mod_cast (show 19 ≤ D.card by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (D.card : ℤ) - 2 by omega)]
  have hs3 : S.card ≤ 3 := by omega
  have hr10 : R.card ≤ 10 := by omega
  have arithmetic : ∀ (q : Fin 19) (r : Fin 11) (t : Fin 4),
      7*r.val + 22*t.val ≤ 4*q.val + 2 →
      q.val*q.val ≤ 20*r.val + 90*t.val + 2*q.val →
      (t.val = 0 ∨
        (t.val = 1 ∧ 5 ≤ q.val ∧ r.val ≤ 5 ∧ (q.val ≤ 6 → r.val = 0) ∧
          (q.val > 6 → (if r.val = 0 then 3 else r.val.choose 2 + (6-r.val)) < q.val)) ∨
        (2 ≤ t.val ∧ t.val ≤ 3 ∧ 11 ≤ q.val ∧ r.val ≤ 3)) := by
    decide
  have bN : 7*R.card + 22*S.card ≤ 4*D.card + 2 := by omega
  exact arithmetic ⟨D.card,by omega⟩ ⟨R.card,by omega⟩ ⟨S.card,by omega⟩
    bN (by exact_mod_cast pairs)

#print axioms cardinalityWeighted_eight_six_triples_remaining

end UnionClosedBoundary

