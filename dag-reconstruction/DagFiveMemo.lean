import DagFiveEval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Nat.ModEq

open scoped BigOperators
open DagPathSquare

namespace DagFiveMemo

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def graph (m : Fin (2^6)) : Graph 4 := fun i j =>
  if i < j then (BitVec.ofFin m).getLsbD (j.val*(j.val-1)/2+i.val) else false

def pack (G : Graph 4) : Fin (2^6) :=
  (BitVec.ofBoolListLE [G 0 1, G 0 2, G 1 2, G 0 3, G 1 3, G 2 3] : BitVec 6).toFin

theorem unpack (G : Graph 4) (gF : Forward G) : graph (pack G) = G := by
  funext i j
  by_cases e : i < j
  · unfold graph
    rw [if_pos e]
    simp only [pack, BitVec.ofFin_toFin, BitVec.getLsbD_ofBoolListLE]
    fin_cases i <;> fin_cases j
    all_goals first | (exfalso; revert e; decide) | rfl
  · have f : G i j = false := Bool.eq_false_iff.mpr (fun h => e (gF _ _ h))
    simp [graph,e,f]

def cardBuffer : Array Nat := #[
4, 17860, 17860, 13619, 17860, 48474, 28822, 13799, 17860, 13619, 13619, 7358, 35716, 59771, 21030, 2940, 17860, 48474, 35716, 59771, 13619, 57250, 21030, 33940, 28822, 13799, 21030, 2940, 21030, 33940, 64763, 42615, 17860, 35716, 48474, 59771, 48474, 31669, 34489, 10233, 28822, 21030, 13799, 2940, 23909, 62515, 54948, 15330, 28822, 23909, 23909, 27975, 13799, 41430, 54948, 39553, 9875, 49179, 49179, 14488, 49179, 14125, 52048, 22048]

def fetched (m : Fin (2^6)) : Nat := cardBuffer[m.val]?.getD 0

theorem fetched_eq (m : Fin (2^6)) : fetched m = DagFive.cardWord (graph m) % 65521 := by
  fin_cases m <;> decide

def key (G : Graph 5) : Nat :=
  let w (p : Fin 5) := fetched (pack (card G p))
  (w 0 + w 1 + w 2 + w 3 + w 4) % 65521

theorem key_spec (G : Graph 5) (gF : Forward G) : key G = DagFive.deckKey G := by
  have he (p : Fin 5) :
      fetched (pack (card G p)) = DagFive.cardWord (card G p) % 65521 := by
    rw [fetched_eq,unpack _ (forward_card gF _)]
  unfold key DagFive.deckKey
  simp only [he]
  have sumspec (f : Fin 5 → Nat) : (∑ p, f p) = (f 0+f 1+f 2+f 3+f 4) := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  rw [sumspec]
  let w (p : Fin 5) := DagFive.cardWord (card G p)
  have f (p : Fin 5) : w p % 65521 ≡ w p [MOD 65521] := by
    change (w p % 65521) % 65521 = w p % 65521
    exact Nat.mod_mod _ _
  exact ((((f 0).add (f 1)).add (f 2)).add (f 3)).add (f 4)

theorem graph5_forward (m : Fin (2^10)) : Forward (DagFive.graph m) := by
  intro i j h
  by_contra e
  simp [DagFive.graph,e] at h

end DagFiveMemo
