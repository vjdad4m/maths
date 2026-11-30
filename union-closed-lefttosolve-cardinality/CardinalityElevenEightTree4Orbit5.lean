import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires5_0, orbitChoiceSorted eightTree4Shape eightTree4Fix5 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires5_0, orbitChoiceValid eightTree4Shape eightTree4Fix5 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree4OrbitOK5 : ∀ q ∈ eightTree4Wires5, orbitChoiceValid eightTree4Shape eightTree4Fix5 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
