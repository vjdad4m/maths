import CardinalityElevenNineTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ nineTree2Wires20_0, orbitChoiceSorted nineTree2Shape nineTree2Fix20 385 q := by decide +kernel
private theorem ok0 : ∀ q ∈ nineTree2Wires20_0, orbitChoiceValid nineTree2Shape nineTree2Fix20 385 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem nineTree2OrbitOK20 : ∀ q ∈ nineTree2Wires20, orbitChoiceValid nineTree2Shape nineTree2Fix20 385 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
