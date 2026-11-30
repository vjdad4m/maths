import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree5Wires4_0, orbitChoiceSorted eightTree5Shape eightTree5Fix4 352 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree5Wires4_0, orbitChoiceValid eightTree5Shape eightTree5Fix4 352 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree5OrbitOK4 : ∀ q ∈ eightTree5Wires4, orbitChoiceValid eightTree5Shape eightTree5Fix4 352 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
