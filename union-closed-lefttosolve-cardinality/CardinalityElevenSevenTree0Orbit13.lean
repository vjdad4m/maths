import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree0Wires13_0, orbitChoiceSorted sevenTree0Shape sevenTree0Fix13 385 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree0Wires13_0, orbitChoiceValid sevenTree0Shape sevenTree0Fix13 385 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem sevenTree0OrbitOK13 : ∀ q ∈ sevenTree0Wires13, orbitChoiceValid sevenTree0Shape sevenTree0Fix13 385 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
