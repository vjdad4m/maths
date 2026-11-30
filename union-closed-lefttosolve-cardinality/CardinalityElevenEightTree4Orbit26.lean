import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires26_0, orbitChoiceSorted eightTree4Shape eightTree4Fix26 641 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires26_0, orbitChoiceValid eightTree4Shape eightTree4Fix26 641 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree4OrbitOK26 : ∀ q ∈ eightTree4Wires26, orbitChoiceValid eightTree4Shape eightTree4Fix26 641 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
