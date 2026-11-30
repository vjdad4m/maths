import CardinalityElevenFiveNoon15Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon15Wires11_0, orbitChoiceSorted fiveCubeShape fiveNoon15Fix11 13 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon15Wires11_0, orbitChoiceValid fiveCubeShape fiveNoon15Fix11 13 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon15OrbitOK11 : ∀ q ∈ fiveNoon15Wires11, orbitChoiceValid fiveCubeShape fiveNoon15Fix11 13 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
