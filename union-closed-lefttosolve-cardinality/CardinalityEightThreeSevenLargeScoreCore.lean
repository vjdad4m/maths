import CardinalityEightMaskScore

namespace UnionClosedBoundary.EightThreeSevenScore
open Finset EightOneSeven EightTwoSeven

def tripleHigh (a b : ℕ) : Bool :=
  let u := a ||| b
  u == 127 || u == 191 || u == 223 || u == 255

def keeps (s a : ℕ) : Bool := (s ||| a == s) || tripleHigh s a

def lowFiveMasks : List ℕ := (List.range 256).filter
  (fun a => decide (3 ≤ width a ∧ width a ≤ 5))

def eligible (H : List ℕ) : List ℕ :=
  lowFiveMasks.filter (fun a => H.all (fun s => keeps s a))

def known (H : List ℕ) : List ℕ := 255::127::191::223::H

def potential (H : List ℕ) (d : ℕ) : ℤ :=
  ((known H).map (scoreMask d)).sum +
    ((eligible H).map (fun a => min 0 (scoreMask d a))).sum

def profitable (H : List ℕ) : Prop := ∃ d ∈ known H, 0 < potential H d
instance (H : List ℕ) : Decidable (profitable H) := by unfold profitable; infer_instance

def pairPool (a b : ℕ) : List ℕ := (List.range 256).filter (fun x =>
  width x == 6 && decide (b < x) && tripleHigh a x && tripleHigh b x)

def triplesPool (a b c : ℕ) : List ℕ := (pairPool a b).filter (fun x =>
  decide (c < x) && tripleHigh c x)

def completion (a b c : ℕ) : Prop :=
  ∃ d ∈ triplesPool a b c, ∃ e ∈ triplesPool a b c, d < e ∧ tripleHigh d e = true

instance (a b c : ℕ) : Decidable (completion a b c) := by unfold completion; infer_instance

def pairCompletion (a b : ℕ) : Prop :=
  ∃ c ∈ pairPool a b, completion a b c

instance (a b : ℕ) : Decidable (pairCompletion a b) := by unfold pairCompletion; infer_instance

def localTail (a b c : ℕ) : Prop :=
  ∀ d ∈ triplesPool a b c, ∀ e ∈ triplesPool a b c,
    d < e → tripleHigh d e = true → profitable [a,b,c,d,e]

instance (a b c : ℕ) : Decidable (localTail a b c) := by
  unfold localTail; infer_instance

def certificateTail (a b : ℕ) : Prop :=
  ∀ c ∈ pairPool a b, localTail a b c

instance (a b : ℕ) : Decidable (certificateTail a b) := by
  unfold certificateTail; infer_instance

end UnionClosedBoundary.EightThreeSevenScore
