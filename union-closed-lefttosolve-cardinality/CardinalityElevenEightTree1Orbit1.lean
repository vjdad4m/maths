import CardinalityElevenEightTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree1Wires1_0, orbitChoiceSorted eightTree1Shape eightTree1Fix1 1792 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree1Wires1_0, orbitChoiceValid eightTree1Shape eightTree1Fix1 1792 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree1OrbitOK1 : ∀ q ∈ eightTree1Wires1, orbitChoiceValid eightTree1Shape eightTree1Fix1 1792 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
