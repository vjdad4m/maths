import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires7_0, orbitChoiceSorted eightTree4Shape eightTree4Fix7 1664 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires7_0, orbitChoiceValid eightTree4Shape eightTree4Fix7 1664 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree4OrbitOK7 : ∀ q ∈ eightTree4Wires7, orbitChoiceValid eightTree4Shape eightTree4Fix7 1664 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
