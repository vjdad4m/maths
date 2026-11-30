import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires4_0, orbitChoiceSorted nineTree2Shape nineTree2Fix4 1408 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires4_0, orbitChoiceValid nineTree2Shape nineTree2Fix4 1408 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem nineTree2OrbitOK4 : ∀ q ∈ nineTree2Wires4, orbitChoiceValid nineTree2Shape nineTree2Fix4 1408 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
