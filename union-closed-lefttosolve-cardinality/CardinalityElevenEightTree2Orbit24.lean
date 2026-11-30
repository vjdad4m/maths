import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree2Wires24_0, orbitChoiceSorted eightTree2Shape eightTree2Fix24 56 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree2Wires24_0, orbitChoiceValid eightTree2Shape eightTree2Fix24 56 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree2OrbitOK24 : ∀ q ∈ eightTree2Wires24, orbitChoiceValid eightTree2Shape eightTree2Fix24 56 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
