import CardinalityElevenFiveNoon26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon26Wires13_0, orbitChoiceSorted fiveCubeShape fiveNoon26Fix13 13 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon26Wires13_0, orbitChoiceValid fiveCubeShape fiveNoon26Fix13 13 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon26OrbitOK13 : ∀ q ∈ fiveNoon26Wires13, orbitChoiceValid fiveCubeShape fiveNoon26Fix13 13 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
