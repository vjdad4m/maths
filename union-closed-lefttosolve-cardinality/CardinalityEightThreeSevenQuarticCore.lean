import CardinalityEightTwoSevenRanksCore
import CardinalityCliquePairCap

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven

def allows (s w : ℕ) : Prop :=
  width w ≤ 5 ∨ w = s ∨ w = 127 ∨ w = 191 ∨ w = 223 ∨ w = 255

instance (s w : ℕ) : Decidable (allows s w) := by unfold allows; infer_instance

def good3 (s a b : ℕ) : Bool := decide (allows s (a ||| b))

def board3 (s : ℕ) : List ℕ := (List.range 256).filter (fun a => width a == 4 && good3 s a s)
def around (s a : ℕ) : List ℕ := (board3 s).filter (fun b => b != a && good3 s a b)

end UnionClosedBoundary.EightThreeSeven
