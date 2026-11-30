import CardinalityElevenFiveNoon26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon26Wires43_0, orbitChoiceSorted fiveCubeShape fiveNoon26Fix43 896 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon26Wires43_0, orbitChoiceValid fiveCubeShape fiveNoon26Fix43 896 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon26OrbitOK43 : ∀ q ∈ fiveNoon26Wires43, orbitChoiceValid fiveCubeShape fiveNoon26Fix43 896 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
