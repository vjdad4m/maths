import CardinalityElevenFiveNoon16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon16Wires10_0, orbitChoiceSorted fiveCubeShape fiveNoon16Fix10 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon16Wires10_0, orbitChoiceValid fiveCubeShape fiveNoon16Fix10 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon16OrbitOK10 : ∀ q ∈ fiveNoon16Wires10, orbitChoiceValid fiveCubeShape fiveNoon16Fix10 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
