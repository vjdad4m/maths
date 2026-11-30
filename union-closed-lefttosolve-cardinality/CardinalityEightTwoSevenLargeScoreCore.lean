import CardinalityEightTwoSevenThreeFast
import CardinalityEightTwoSexticComplete

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

def sexticKeeps (s a : ℕ) : Bool := (s ||| a == s) || fastHigh s a

def scoreMask (d a : ℕ) : ℤ :=
  let r : ℤ := width a
  let k : ℤ := width d
  let j : ℤ := width (a ||| d)
  (2*r+1)*(r+k-j) - (r+1)*k

def lowerMasks : List ℕ := (List.range 256).filter (fun a => decide (3 ≤ width a ∧ width a ≤ 4))

def viable (H : List ℕ) : List ℕ := lowerMasks.filter (fun a => H.all (fun s => sexticKeeps s a))

def profileScore (H : List ℕ) (d : ℕ) : ℤ :=
  ((255::127::191::H).map (scoreMask d)).sum +
    ((viable H).map (fun a => min 0 (scoreMask d a))).sum

def sourceOfScore (H : List ℕ) : Prop :=
  0 < profileScore H 255 ∨ 0 < profileScore H 127 ∨ 0 < profileScore H 191

instance (H : List ℕ) : Decidable (sourceOfScore H) := by unfold sourceOfScore; infer_instance

def fourHighValid (a b c d : ℕ) : Bool :=
  fastHigh a b && fastHigh a c && fastHigh a d &&
    fastHigh b c && fastHigh b d && fastHigh c d

end UnionClosedBoundary.EightTwoSeven
