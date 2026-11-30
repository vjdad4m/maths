import CardinalityNineScoresByProfile
import CardinalityNineBlockLabels
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask

def xslot (x : Bool) : ℕ := if x then 0 else 5
def yslot (x y : Bool) : ℕ := if y then (if x then 1 else 0) else (if x then 5 else 6)
def xflag (x : Bool) : ℕ := 1 <<< xslot x
def yflag (x y : Bool) : ℕ := 1 <<< yslot x y
def restFive (x y : Bool) : ℕ := 31 ^^^ (if x then xflag x else 0) ^^^ (if y then yflag x y else 0)
def twoOcticFiveHigh (x y : Bool) : List ℕ := [31, 511 ^^^ xflag x, 511 ^^^ yflag x y, 511]
def belowSixOrAboveSeven (a : ℕ) : Bool := decide (width a ≤ 5) || decide (8 ≤ width a)

structure TwoOcticFiveWitness where
  q : ℕ
  groups : List (List ℕ)

def twoOcticFiveData : Bool → Bool → TwoOcticFiveWitness
  | false, false => ⟨391, [[248, 376, 25, 233, 234, 236, 241, 242, 244, 440, 472, 488, 496, 353], [232, 368, 26, 361, 362, 364], [240, 360, 28, 369, 370, 372], [224, 27], [352, 29], [30, 226, 356, 424, 464], [225, 354, 432, 456, 11], [228, 13], [480, 14], [19, 416], [21, 448], [22]]⟩
  | false, true => ⟨206, [[369, 433, 19, 241, 355, 357, 361, 370, 372, 376, 465, 481, 496, 418], [353, 432, 21, 419, 421, 425], [368, 417, 25, 434, 436, 440], [352, 23], [416, 27], [29, 225, 356, 424, 464], [240, 354, 420, 449, 7], [360, 11], [480, 13], [22, 224], [26, 448], [28]]⟩
  | true, false => ⟨206, [[369, 433, 19, 241, 355, 357, 361, 370, 372, 376, 465, 481, 496, 418], [353, 432, 21, 419, 421, 425], [368, 417, 25, 434, 436, 440], [352, 23], [416, 27], [29, 225, 356, 424, 464], [240, 354, 420, 449, 7], [360, 11], [480, 13], [22, 224], [26, 448], [28]]⟩
  | true, true => ⟨124, [[419, 451, 7, 227, 355, 421, 422, 425, 426, 433, 434, 481, 482, 452], [417, 450, 11, 453, 457, 465], [418, 449, 19, 454, 458, 466], [416, 15], [448, 23], [27, 225, 354, 424, 464], [226, 353, 420, 456, 13], [432, 14], [480, 21], [22, 224], [25, 352], [26]]⟩

set_option maxRecDepth 16000 in
theorem twoOcticFiveCert : ∀ x y : Bool, profileCertificate (twoOcticFiveHigh x y)
    belowSixOrAboveSeven true (twoOcticFiveData x y).q (twoOcticFiveData x y).groups := by decide +kernel

#print axioms twoOcticFiveCert
end UnionClosedBoundary.NineMask
