import DagPathSquare
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open Finset
open scoped BigOperators
open DagPathSquare

namespace DagOrderedDeck

def PairCount (G : Graph (n+1)) (u v : Fin n) : ℕ :=
  ∑ p : Fin (n+1), wt (card G p u v)

theorem pairCount_eq {G H : Graph (n+1)}
    (d : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p, card G p = card H (π p))
    (u v : Fin n) : PairCount G u v = PairCount H u v := by
  obtain ⟨π,hπ⟩ := d
  unfold PairCount
  calc
    _ = ∑ p : Fin (n+1), wt (card H (π p) u v) :=
      Finset.sum_congr rfl (fun p _ => by rw [hπ p])
    _ = _ := Equiv.sum_comp π (fun p => wt (DagPathSquare.card H p u v))

def spine (G : Graph (m+2)) (i : Fin (m+1)) : ℕ :=
  wt (G i.castSucc i.succ)

def skip (G : Graph (m+2)) (i : Fin m) : ℕ :=
  wt (G i.castSucc.castSucc i.succ.succ)

theorem spine_le (G : Graph (m+2)) (i : Fin (m+1)) : spine G i ≤ 1 := by
  unfold spine wt
  split <;> decide

theorem skip_le (G : Graph (m+2)) (i : Fin m) : skip G i ≤ 1 := by
  unfold skip wt
  split <;> decide

theorem localEquation (G : Graph (m+2)) (i : Fin m) :
    PairCount G i.castSucc i.succ =
      (i.val+1) * spine G i.succ + skip G i + (m-i.val) * spine G i.castSucc := by
  let a := i.castSucc.castSucc
  let b := i.succ.castSucc
  have aV : a.val = i.val := rfl
  have bV : b.val = i.val+1 := rfl
  have equiv (p : Fin (m+2)) : wt (card G p i.castSucc i.succ) =
      (if p ∈ Iic a then spine G i.succ else 0) +
      (if p = b then skip G i else 0) +
      (if p ∈ Ioi b then spine G i.castSucc else 0) := by
    by_cases h : p ≤ a
    · have h' : p ≤ b := by change p.val ≤ b.val; change p.val ≤ a.val at h; omega
      have n' : p ≠ b := by
        intro hpb
        have e := congrArg Fin.val hpb
        change p.val ≤ a.val at h
        omega
      simp only [mem_Iic, mem_Ioi, if_pos h, if_neg n', if_neg (not_lt_of_ge h'),
        add_zero, DagPathSquare.card, Fin.succAbove_of_le_castSucc _ _ h,
        Fin.succAbove_of_le_castSucc _ _ h', spine, Fin.succ_castSucc]
    · by_cases h' : b < p
      · have h'' : a < p := lt_of_not_ge h
        have nb : p ≠ b := ne_of_gt h'
        simp only [mem_Iic, mem_Ioi, if_neg h, if_neg nb, if_pos h', zero_add,
          DagPathSquare.card, Fin.succAbove_of_castSucc_lt _ _ h'', Fin.succAbove_of_castSucc_lt _ _ h',
          spine, Fin.succ_castSucc]
      · have hpb : p = b := by
          change ¬ p.val ≤ a.val at h
          change ¬ b.val < p.val at h'
          exact Fin.ext (by omega)
        simp only [mem_Iic, mem_Ioi, if_neg h, if_pos hpb, if_neg h', add_zero, zero_add,
          DagPathSquare.card, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h),
          Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h'), skip]
  unfold PairCount
  rw [Finset.sum_congr rfl (fun p _ => equiv p), Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have l : (Finset.univ.filter (fun p => p ∈ Iic a)) = Iic a := by ext p; simp
  have r : (Finset.univ.filter (fun p => p ∈ Ioi b)) = Ioi b := by ext p; simp
  rw [Finset.sum_ite, Finset.sum_ite, Finset.sum_ite, l, r]
  have mid : (Finset.univ.filter (fun p => p = b)) = {b} := by ext p; simp
  rw [mid]
  simp only [Finset.sum_const, Finset.card_singleton, mul_zero, add_zero,
    nsmul_eq_mul, Fin.card_Iic, Fin.card_Ioi, aV, bV]
  have he : m + 2 - 1 - (i.val + 1) = m - i.val := by omega
  rw [he]
  simp

theorem spine_agreement {G H : Graph (m+2)} (hm : 5 ≤ m)
    (d : ∃ π : Equiv.Perm (Fin (m+2)), ∀ p, card G p = card H (π p)) :
    ∀ i : Fin (m+1), spine G i = spine H i := by
  have eq (i : Fin m) :
      (i.val+1) * spine G i.succ + skip G i + (m-i.val) * spine G i.castSucc =
      (i.val+1) * spine H i.succ + skip H i + (m-i.val) * spine H i.castSucc := by
    rw [← localEquation, ← localEquation]
    exact pairCount_eq d _ _
  have anchor0 : spine G (⟨1, by omega⟩ : Fin (m+1)) =
      spine H (⟨1, by omega⟩ : Fin (m+1)) := by
    let a : Fin m := ⟨1, by omega⟩
    have ee := eq a
    have he : m - 1 ≥ 4 := by omega
    change 2 * spine G a.succ + skip G a + (m-1)*spine G a.castSucc =
      2 * spine H a.succ + skip H a + (m-1)*spine H a.castSucc at ee
    have g0 := spine_le G a.castSucc
    have h0 := spine_le H a.castSucc
    have g1 := spine_le G a.succ
    have h1 := spine_le H a.succ
    have sg := skip_le G a
    have sh := skip_le H a
    rcases (show spine G a.castSucc = 0 ∨ spine G a.castSucc = 1 by omega) with hG | hG <;>
      rcases (show spine H a.castSucc = 0 ∨ spine H a.castSucc = 1 by omega) with hH | hH <;>
      simp only [hG,hH,mul_zero,mul_one] at ee <;>
      change spine G a.castSucc = spine H a.castSucc <;> omega
  have extend (i : Fin m) (hi : 1 ≤ i.val) (e : spine G i.castSucc = spine H i.castSucc) :
      spine G i.succ = spine H i.succ := by
    have ee := eq i
    rw [e, Nat.add_right_cancel_iff] at ee
    have g := spine_le G i.succ
    have h := spine_le H i.succ
    have sg := skip_le G i
    have sh := skip_le H i
    rcases (show spine G i.succ = 0 ∨ spine G i.succ = 1 by omega) with hg | hg <;>
      rcases (show spine H i.succ = 0 ∨ spine H i.succ = 1 by omega) with hh | hh <;>
      simp only [hg,hh,mul_zero,mul_one] at ee <;> omega
  have zero : spine G (0 : Fin (m+1)) = spine H (0 : Fin (m+1)) := by
    let a : Fin m := ⟨0, by omega⟩
    have hA : spine G a.succ = spine H a.succ := anchor0
    have ee := eq a
    rw [hA] at ee
    change 1 * spine H a.succ + skip G a + m * spine G a.castSucc =
      1 * spine H a.succ + skip H a + m * spine H a.castSucc at ee
    have g := spine_le G a.castSucc
    have h := spine_le H a.castSucc
    have sg := skip_le G a
    have sh := skip_le H a
    rcases (show spine G a.castSucc = 0 ∨ spine G a.castSucc = 1 by omega) with hg | hg <;>
      rcases (show spine H a.castSucc = 0 ∨ spine H a.castSucc = 1 by omega) with hh | hh <;>
      simp only [hg,hh,mul_zero,mul_one] at ee <;>
      change spine G a.castSucc = spine H a.castSucc <;> omega
  have all (k : ℕ) (hk : k < m+1) : spine G ⟨k,hk⟩ = spine H ⟨k,hk⟩ := by
    induction k with
    | zero => exact zero
    | succ k ih =>
      by_cases hz : k = 0
      · subst k; exact anchor0
      let i : Fin m := ⟨k, by omega⟩
      exact extend i (by change 1 ≤ k; omega) (ih (by omega))
  intro i
  exact all i.val i.isLt

/-- At least seven vertices suffice to reconstruct every ordered forward digraph.
Unlike the unordered case, no spanning path or shortcuts are needed. -/
theorem reconstruct_ordered {G H : Graph (m+2)} (hm : 5 ≤ m)
    (gF : Forward G) (hF : Forward H)
    (d : ∃ π : Equiv.Perm (Fin (m+2)), ∀ p, card G p = card H (π p)) :
    G = H := by
  apply ordered_reconstruct_agree gF hF _ d
  intro a b hab
  have ha : a ≠ Fin.last (m+1) := by
    intro ha
    have ha' : a.val = m+1 := congrArg Fin.val ha
    have hb := b.isLt
    omega
  let i := a.castPred ha
  have ia : i.castSucc = a := Fin.castSucc_castPred _ _
  have ib : i.succ = b := by
    apply Fin.ext
    have hi : i.val = a.val := congrArg Fin.val ia
    change i.val+1 = b.val
    omega
  exact wt_inj (by simpa only [spine, ia, ib] using spine_agreement hm d i)

#print axioms reconstruct_ordered
end DagOrderedDeck
