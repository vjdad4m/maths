import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree5Wires5_0, orbitChoiceSorted eightTree5Shape eightTree5Fix5 1344 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree5Wires5_0, orbitChoiceValid eightTree5Shape eightTree5Fix5 1344 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree5OrbitOK5 : ∀ q ∈ eightTree5Wires5, orbitChoiceValid eightTree5Shape eightTree5Fix5 1344 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
