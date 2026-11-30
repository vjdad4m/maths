import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires41_0, orbitChoiceSorted eightTree3Shape eightTree3Fix41 1540 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires41_0, orbitChoiceValid eightTree3Shape eightTree3Fix41 1540 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem eightTree3OrbitOK41 : ∀ q ∈ eightTree3Wires41, orbitChoiceValid eightTree3Shape eightTree3Fix41 1540 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
