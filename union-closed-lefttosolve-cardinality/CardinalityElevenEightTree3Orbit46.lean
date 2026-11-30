import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires46_0, orbitChoiceSorted eightTree3Shape eightTree3Fix46 1537 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires46_0, orbitChoiceValid eightTree3Shape eightTree3Fix46 1537 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree3OrbitOK46 : ∀ q ∈ eightTree3Wires46, orbitChoiceValid eightTree3Shape eightTree3Fix46 1537 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
