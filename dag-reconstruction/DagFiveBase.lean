import DagRecognize
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
open DagPathSquare

namespace DagFive

set_option maxRecDepth 4096

def graph (m : Fin (2^10)) : Graph 5 := fun i j =>
  if i < j then (BitVec.ofFin m).getLsbD (j.val*(j.val-1)/2+i.val) else false

def pack (G : Graph 5) : Fin (2^10) :=
  (BitVec.ofBoolListLE [
    G 0 1,
    G 0 2, G 1 2,
    G 0 3, G 1 3, G 2 3,
    G 0 4, G 1 4, G 2 4, G 3 4
  ] : BitVec 10).toFin

theorem unpack (G : Graph 5) (gF : Forward G) : graph (pack G) = G := by
  funext i j
  by_cases e : i < j
  · unfold graph
    rw [if_pos e]
    simp only [pack, BitVec.ofFin_toFin, BitVec.getLsbD_ofBoolListLE]
    fin_cases i <;> fin_cases j
    all_goals first | (exfalso; revert e; decide) | rfl
  · have f : G i j = false := Bool.eq_false_iff.mpr (fun h => e (gF _ _ h))
    simp [graph,e,f]

def degreePair (G : Graph 4) (v : Fin 4) : Nat :=
  (∑ w, wt (G w v)) + 4*(∑ w, wt (G v w))

theorem degreePair_iso {G H : Graph 4} (σ : Equiv.Perm (Fin 4))
    (h : ∀ i j, G i j = H (σ i) (σ j)) (v : Fin 4) :
    degreePair G v = degreePair H (σ v) := by
  unfold degreePair
  simp only [h]
  rw [Equiv.sum_comp σ (fun w => wt (H w (σ v))),
    Equiv.sum_comp σ (fun w => wt (H (σ v) w))]

def cardWord (G : Graph 4) : Nat :=
  (∑ v, (64 : Nat) ^ degreePair G v) +
  ∑ v, ∑ w, if G v w then (64 : Nat) ^ (16+16*degreePair G v+degreePair G w) else 0

theorem cardWord_iso {G H : Graph 4} (h : Iso G H) : cardWord G = cardWord H := by
  obtain ⟨σ,hs⟩ := h
  have hd := degreePair_iso σ hs
  unfold cardWord
  simp only [hd,hs]
  congr 1
  · exact Equiv.sum_comp σ (fun v => (64 : Nat) ^ degreePair H v)
  · calc
      _ = ∑ v, ∑ w, if H (σ v) w then (64 : Nat) ^
          (16+16*degreePair H (σ v)+degreePair H w) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        exact Equiv.sum_comp σ (fun w => if H (σ v) w then
          (64 : Nat) ^ (16+16*degreePair H (σ v)+degreePair H w) else 0)
      _ = _ := Equiv.sum_comp σ (fun v => ∑ w, if H v w then
          (64 : Nat) ^ (16+16*degreePair H v+degreePair H w) else 0)

def deckKey (G : Graph 5) : Nat :=
  (∑ p, cardWord (card G p)) % 65521

theorem deckKey_eq {G H : Graph 5} (d : SameDeck G H) : deckKey G = deckKey H := by
  obtain ⟨π,hπ⟩ := d
  unfold deckKey
  congr 1
  calc
    _ = ∑ p, cardWord (card H (π p)) :=
      Finset.sum_congr rfl (fun p _ => cardWord_iso (hπ p))
    _ = _ := Equiv.sum_comp π (fun p => cardWord (card H p))

end DagFive
