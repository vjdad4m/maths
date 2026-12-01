import DagFiveBase
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
open DagPathSquare

namespace DagFiveEval

private def sum4 (f : Fin 4 → Nat) : Nat := f 0 + f 1 + f 2 + f 3
private def sum5 (f : Fin 5 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

private theorem sum4_spec (f : Fin 4 → Nat) : sum4 f = ∑ i, f i := by
  simp [sum4, Fin.sum_univ_succ, Nat.add_assoc]

private theorem sum5_spec (f : Fin 5 → Nat) : sum5 f = ∑ i, f i := by
  simp [sum5, Fin.sum_univ_succ, Nat.add_assoc]

private def degreeRaw (G : Graph 4) (v : Fin 4) : Nat :=
  sum4 (fun w => wt (G w v)) + 4*(sum4 (fun w => wt (G v w)))

private theorem degreeRaw_spec (G : Graph 4) (v : Fin 4) :
    degreeRaw G v = DagFive.degreePair G v := by
  simp [degreeRaw, DagFive.degreePair, sum4_spec]

private def degreeMemo (G : Graph 4) : Fin 4 → Nat :=
  let d0 := degreeRaw G 0
  let d1 := degreeRaw G 1
  let d2 := degreeRaw G 2
  let d3 := degreeRaw G 3
  fun v => match v.val with
  | 0 => d0
  | 1 => d1
  | 2 => d2
  | _ => d3

private theorem degreeMemo_spec (G : Graph 4) (v : Fin 4) :
    degreeMemo G v = DagFive.degreePair G v := by
  rw [← degreeRaw_spec]
  fin_cases v <;> rfl

private def cardWord (G : Graph 4) : Nat :=
  let d := degreeMemo G
  sum4 (fun v => (64 : Nat) ^ d v) +
  sum4 (fun v => sum4 (fun w => if G v w then (64 : Nat) ^ (16+16*d v+d w) else 0))

private theorem cardWord_spec (G : Graph 4) : cardWord G = DagFive.cardWord G := by
  simp [cardWord, DagFive.cardWord, sum4_spec, degreeMemo_spec]

def deckKey (G : Graph 5) : Nat :=
  sum5 (fun p => cardWord (card G p)) % 65521

theorem deckKey_spec (G : Graph 5) : deckKey G = DagFive.deckKey G := by
  simp [deckKey, DagFive.deckKey, sum5_spec, cardWord_spec]

end DagFiveEval
