import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree0Wires2_0, orbitChoiceSorted eightTree0Shape eightTree0Fix2 1792 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree0Wires2_0, orbitChoiceValid eightTree0Shape eightTree0Fix2 1792 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree0OrbitOK2 : ∀ q ∈ eightTree0Wires2, orbitChoiceValid eightTree0Shape eightTree0Fix2 1792 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
