import CardinalityElevenFiveNoon24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon24Wires35_0, orbitChoiceSorted fiveCubeShape fiveNoon24Fix35 109 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon24Wires35_0, orbitChoiceValid fiveCubeShape fiveNoon24Fix35 109 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon24OrbitOK35 : ∀ q ∈ fiveNoon24Wires35, orbitChoiceValid fiveCubeShape fiveNoon24Fix35 109 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
