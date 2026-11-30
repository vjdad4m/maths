import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree2Wires3_0, orbitChoiceSorted eightTree2Shape eightTree2Fix3 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree2Wires3_0, orbitChoiceValid eightTree2Shape eightTree2Fix3 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree2OrbitOK3 : ∀ q ∈ eightTree2Wires3, orbitChoiceValid eightTree2Shape eightTree2Fix3 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
