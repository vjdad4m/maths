import DagOrderedDeck
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
open Finset
open scoped BigOperators
open DagOrderedDeck DagPathSquare

namespace DagPairSmall

theorem sixFirst (G : Graph 6) :
    PairCount G (0 : Fin 5) (1 : Fin 5) =
    wt (G 1 2) + wt (G 0 2) + 4 * wt (G 0 1) := by
  simp [PairCount, Fin.sum_univ_succ, DagPathSquare.card, Fin.succAbove]
  omega


theorem wt_le (x : Bool) : wt x ≤ 1 := by cases x <;> decide

theorem reconstruct_six {G H : Graph 6}
    (gF : Forward G) (hF : Forward H)
    (d : ∃ π : Equiv.Perm (Fin 6), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p)) :
    G = H := by
  have e01 := pairCount_eq d (0 : Fin 5) (1 : Fin 5)
  have e12 := pairCount_eq d (1 : Fin 5) (2 : Fin 5)
  have e23 := pairCount_eq d (2 : Fin 5) (3 : Fin 5)
  have e34 := pairCount_eq d (3 : Fin 5) (4 : Fin 5)
  have e02 := pairCount_eq d (0 : Fin 5) (2 : Fin 5)
  simp [PairCount, Fin.sum_univ_succ, DagPathSquare.card, Fin.succAbove] at e01 e12 e23 e34 e02
  have g01 := wt_le (G 0 1)
  have g12 := wt_le (G 1 2)
  have g23 := wt_le (G 2 3)
  have g34 := wt_le (G 3 4)
  have g45 := wt_le (G 4 5)
  have g02 := wt_le (G 0 2)
  have g13 := wt_le (G 1 3)
  have g24 := wt_le (G 2 4)
  have g35 := wt_le (G 3 5)
  have g03 := wt_le (G 0 3)
  have h01 := wt_le (H 0 1)
  have h12 := wt_le (H 1 2)
  have h23 := wt_le (H 2 3)
  have h34 := wt_le (H 3 4)
  have h45 := wt_le (H 4 5)
  have h02 := wt_le (H 0 2)
  have h13 := wt_le (H 1 3)
  have h24 := wt_le (H 2 4)
  have h35 := wt_le (H 3 5)
  have h03 := wt_le (H 0 3)
  have eA : G 0 1 = H 0 1 := wt_inj (by omega)
  have eE : G 4 5 = H 4 5 := wt_inj (by omega)
  have eB : G 1 2 = H 1 2 := wt_inj (by omega)
  have eC : G 2 3 = H 2 3 := wt_inj (by omega)
  have eD : G 3 4 = H 3 4 := wt_inj (by omega)
  apply ordered_reconstruct_agree gF hF _ d
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab <;> assumption

#print axioms reconstruct_six

def twoArcCount (G : Graph 5) : ℕ :=
  ∑ p : Fin 5, wt (DagPathSquare.card G p 0 1) * wt (DagPathSquare.card G p 1 2)

theorem twoArcCount_eq {G H : Graph 5}
    (d : ∃ π : Equiv.Perm (Fin 5), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p)) :
    twoArcCount G = twoArcCount H := by
  obtain ⟨π,hπ⟩ := d
  unfold twoArcCount
  calc
    _ = ∑ p : Fin 5, wt (DagPathSquare.card H (π p) 0 1) * wt (DagPathSquare.card H (π p) 1 2) :=
      Finset.sum_congr rfl (fun p _ => by rw [hπ p])
    _ = _ := Equiv.sum_comp π (fun p =>
      wt (DagPathSquare.card H p 0 1) * wt (DagPathSquare.card H p 1 2))

theorem reconstruct_five {G H : Graph 5}
    (gF : Forward G) (hF : Forward H)
    (d : ∃ π : Equiv.Perm (Fin 5), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p)) :
    G = H := by
  have e01 := pairCount_eq d (0 : Fin 4) (1 : Fin 4)
  have e12 := pairCount_eq d (1 : Fin 4) (2 : Fin 4)
  have e23 := pairCount_eq d (2 : Fin 4) (3 : Fin 4)
  simp [PairCount, Fin.sum_univ_succ, DagPathSquare.card, Fin.succAbove] at e01 e12 e23
  have p := twoArcCount_eq d
  simp [twoArcCount, Fin.sum_univ_succ, DagPathSquare.card, Fin.succAbove] at p
  have g01 := wt_le (G 0 1)
  have g02 := wt_le (G 0 2)
  have g12 := wt_le (G 1 2)
  have g13 := wt_le (G 1 3)
  have g23 := wt_le (G 2 3)
  have g24 := wt_le (G 2 4)
  have g34 := wt_le (G 3 4)
  have h01 := wt_le (H 0 1)
  have h02 := wt_le (H 0 2)
  have h12 := wt_le (H 1 2)
  have h13 := wt_le (H 1 3)
  have h23 := wt_le (H 2 3)
  have h24 := wt_le (H 2 4)
  have h34 := wt_le (H 3 4)
  have eA : wt (G 0 1) = wt (H 0 1) := by omega
  have eD : wt (G 3 4) = wt (H 3 4) := by omega
  have e13 : wt (G 1 3) = wt (H 1 3) := by omega
  have eB : wt (G 1 2) = wt (H 1 2) := by
    by_contra neq
    rcases (show wt (G 1 2) = 0 ∨ wt (G 1 2) = 1 by omega) with ha | ha
    · have hb : wt (H 1 2) = 1 := by omega
      have gc : wt (G 0 2) = 1 := by omega
      have hc : wt (H 0 2) = 0 := by omega
      have gd : wt (G 2 3) = 1 := by omega
      have hd : wt (H 2 3) = 0 := by omega
      simp only [eA,e13,ha,hb,gc,hc,gd,hd,mul_zero,mul_one,
        add_zero,zero_add] at p
      omega
    · have hb : wt (H 1 2) = 0 := by omega
      have gc : wt (G 0 2) = 0 := by omega
      have hc : wt (H 0 2) = 1 := by omega
      have gd : wt (G 2 3) = 0 := by omega
      have hd : wt (H 2 3) = 1 := by omega
      simp only [eA,e13,ha,hb,gc,hc,gd,hd,mul_zero,mul_one,
        add_zero,zero_add] at p
      omega
  have eC : wt (G 2 3) = wt (H 2 3) := by omega
  have cA := wt_inj eA
  have cB := wt_inj eB
  have cC := wt_inj eC
  have cD := wt_inj eD
  apply ordered_reconstruct_agree gF hF _ d
  intro a b hab
  fin_cases a <;> fin_cases b <;> norm_num at hab <;> assumption

theorem reconstruct_all {G H : Graph (n+1)} (hn : 4 ≤ n)
    (gF : Forward G) (hF : Forward H)
    (d : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p)) :
    G = H := by
  by_cases h4 : n = 4
  · subst n
    exact reconstruct_five gF hF d
  by_cases h5 : n = 5
  · subst n
    exact reconstruct_six gF hF d
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  exact reconstruct_ordered (show 5 ≤ m by omega) gF hF d

def fourA : Graph 4 := fun i j => (i == 0 && j == 3) || (i == 1 && j == 2)
def fourB : Graph 4 := fun i j => (i == 0 && j == 2) || (i == 1 && j == 3)

theorem four_collision : Forward fourA ∧ Forward fourB ∧ fourA ≠ fourB ∧
    (∃ π : Equiv.Perm (Fin 4), ∀ p, DagPathSquare.card fourA p = DagPathSquare.card fourB (π p)) := by
  refine ⟨by unfold Forward; decide, by unfold Forward; decide, fun h => ?_, ?_⟩
  · have e := congrFun (congrFun h (0 : Fin 4)) (3 : Fin 4)
    change true = false at e
    cases e
  · let π : Equiv.Perm (Fin 4) :=
      (Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (2 : Fin 4) 3)
    refine ⟨π, fun p => ?_⟩
    funext i j
    revert p i j
    decide

#print axioms reconstruct_five
#print axioms reconstruct_all
#print axioms four_collision

def upper (G : Graph n) : Graph n := fun i j => if i < j then G i j else false

theorem forward_upper (G : Graph n) : Forward (upper G) := by
  intro i j h
  by_contra h'
  simp [upper,h'] at h

theorem card_upper (G : Graph (n+1)) (p : Fin (n+1)) :
    DagPathSquare.card (upper G) p = upper (DagPathSquare.card G p) := by
  funext i j
  unfold DagPathSquare.card upper
  simp only [(Fin.strictMono_succAbove p).lt_iff_lt]

def transpose (G : Graph n) : Graph n := fun i j => G j i

theorem card_transpose (G : Graph (n+1)) (p : Fin (n+1)) :
    DagPathSquare.card (transpose G) p = transpose (DagPathSquare.card G p) := rfl

/-- One coordinate of the ordered deck gives a weighted count of its two possible
parents. For diagonal coordinates there is no deletion-in-the-middle term. -/
theorem diagonalEquation (G : Graph (n+1)) (i : Fin n) :
    PairCount G i i = (i.val+1)*wt (G i.succ i.succ) + (n-i.val)*wt (G i.castSucc i.castSucc) := by
  have eq (p : Fin (n+1)) : wt (DagPathSquare.card G p i i) =
        (if p ∈ Iic i.castSucc then wt (G i.succ i.succ) else 0) +
        (if p ∈ Ioi i.castSucc then wt (G i.castSucc i.castSucc) else 0) := by
    by_cases h : p ≤ i.castSucc
    · simp only [mem_Iic, mem_Ioi, if_pos h, if_neg (not_lt_of_ge h), add_zero,
        DagPathSquare.card, Fin.succAbove_of_le_castSucc _ _ h]
    · simp only [mem_Iic, mem_Ioi, if_neg h, if_pos (lt_of_not_ge h), zero_add,
        DagPathSquare.card, Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge h)]
  unfold PairCount
  rw [Finset.sum_congr rfl (fun p _ => eq p), Finset.sum_add_distrib]
  have l : (Finset.univ.filter (fun p => p ∈ Iic i.castSucc)) = Iic i.castSucc := by ext p; simp
  have r : (Finset.univ.filter (fun p => p ∈ Ioi i.castSucc)) = Ioi i.castSucc := by ext p; simp
  rw [Finset.sum_ite, Finset.sum_ite, l, r]
  simp [Finset.sum_const, Fin.card_Iic, Fin.card_Ioi]

theorem diagonal_agreement {G H : Graph (n+1)} (hn : 2 ≤ n)
    (d : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p))
    (j : Fin (n+1)) : G j j = H j j := by
  have eq (i : Fin n) :
      (i.val+1)*wt (G i.succ i.succ) + (n-i.val)*wt (G i.castSucc i.castSucc) =
      (i.val+1)*wt (H i.succ i.succ) + (n-i.val)*wt (H i.castSucc i.castSucc) := by
    rw [← diagonalEquation, ← diagonalEquation]
    exact pairCount_eq d i i
  have base : wt (G 0 0) = wt (H 0 0) := by
    let i : Fin n := ⟨0, by omega⟩
    have ee := eq i
    change 1 * wt (G i.succ i.succ) + n * wt (G 0 0) =
      1 * wt (H i.succ i.succ) + n * wt (H 0 0) at ee
    have a := wt_le (G 0 0)
    have b := wt_le (H 0 0)
    have c := wt_le (G i.succ i.succ)
    have e := wt_le (H i.succ i.succ)
    rcases (show wt (G 0 0) = 0 ∨ wt (G 0 0) = 1 by omega) with g | g <;>
      rcases (show wt (H 0 0) = 0 ∨ wt (H 0 0) = 1 by omega) with h | h <;>
      simp only [g,h,mul_zero,mul_one,one_mul] at ee <;> omega
  have all (k : ℕ) (hk : k < n+1) :
      wt (G ⟨k,hk⟩ ⟨k,hk⟩) = wt (H ⟨k,hk⟩ ⟨k,hk⟩) := by
    induction k with
    | zero => exact base
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      have e : wt (G i.castSucc i.castSucc) = wt (H i.castSucc i.castSucc) := ih (by omega)
      have ee := eq i
      rw [e, Nat.add_right_cancel_iff] at ee
      exact Nat.eq_of_mul_eq_mul_left (by omega) ee
  exact wt_inj (all j.val j.isLt)

/-- Ordered Boolean relations, including directed edges and loops, are reconstructible
from their order-preserving single-deletion decks at every size at least five. -/
theorem reconstruct_boolean_ordered {G H : Graph (n+1)} (hn : 4 ≤ n)
    (d : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p, DagPathSquare.card G p = DagPathSquare.card H (π p)) :
    G = H := by
  obtain ⟨π,hπ⟩ := d
  have up : upper G = upper H :=
    reconstruct_all hn (forward_upper G) (forward_upper H)
      ⟨π,fun p => by rw [card_upper, card_upper, hπ p]⟩
  have lo : upper (transpose G) = upper (transpose H) :=
    reconstruct_all hn (forward_upper (transpose G)) (forward_upper (transpose H))
      ⟨π,fun p => by rw [card_upper, card_upper, card_transpose, card_transpose,hπ p]⟩
  funext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simpa only [upper,if_pos hij] using congrFun (congrFun up i) j
  · exact diagonal_agreement (by omega) ⟨π,hπ⟩ i
  · simpa only [upper,if_pos hji,transpose] using congrFun (congrFun lo j) i

#print axioms reconstruct_boolean_ordered

/-- The Manvel–Stockmeyer principal-submatrix reconstruction theorem, for entries
in an arbitrary type. The hypothesis matches the cards with multiplicity, preserving
the order of the remaining rows and columns. -/
theorem reconstruct_matrix {α : Type*} {A B : Fin (n+1) → Fin (n+1) → α}
    (hn : 4 ≤ n) (d : ∃ π : Equiv.Perm (Fin (n+1)), ∀ p (i j : Fin n),
      A (p.succAbove i) (p.succAbove j) = B ((π p).succAbove i) ((π p).succAbove j)) :
    A = B := by
  classical
  obtain ⟨π, hπ⟩ := d
  funext i j
  let v := A i j
  let G : Graph (n+1) := fun a b => decide (A a b = v)
  let H : Graph (n+1) := fun a b => decide (B a b = v)
  have eq : G = H := reconstruct_boolean_ordered hn ⟨π, fun p => by
    funext a b
    simp only [DagPathSquare.card,G,H,hπ p a b]⟩
  have h : decide (B i j = v) = true := by
    rw [← show G i j = decide (B i j = v) from congrFun (congrFun eq i) j]
    simp [G,v]
  exact (of_decide_eq_true h).symm

#print axioms reconstruct_matrix
end DagPairSmall
