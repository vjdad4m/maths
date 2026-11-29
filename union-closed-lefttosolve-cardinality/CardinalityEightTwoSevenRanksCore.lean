import CardinalityEightOneSevenBoard
import CardinalityCliqueAudit

namespace UnionClosedBoundary.EightTwoSeven
open Finset EightOneSeven

def sixMasks : Finset ℕ := ((List.range 256).filter (fun a => width a == 6)).toFinset

def allows (S : Finset ℕ) (w : ℕ) : Prop :=
  width w ≤ 5 ∨ w ∈ S ∨ w = 127 ∨ w = 191 ∨ w = 255

instance allowedDec (S : Finset ℕ) (w : ℕ) : Decidable (allows S w) := by
  unfold allows
  infer_instance

def good (S : Finset ℕ) (a b : ℕ) : Bool := decide (allows S (a ||| b))

def board (S : Finset ℕ) (r : ℕ) : List ℕ :=
  (List.range 256).filter (fun a => width a == r && (
    decide (∀ s ∈ S, allows S (a ||| s))))

def quinticJoins (Q : Finset ℕ) : Finset ℕ :=
  ((Q ×ˢ Q).image (fun p => p.1 ||| p.2)).filter (fun a => width a = 5)

def sexticPairValid (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, allows S (a ||| b)

instance sexticPairValidDec (S : Finset ℕ) : Decidable (sexticPairValid S) := by
  unfold sexticPairValid
  infer_instance

def smallSexticProfiles := sixMasks.powersetCard 2

end UnionClosedBoundary.EightTwoSeven
