import CardinalityElevenFiveNoon20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon20Wires5_0, orbitChoiceSorted fiveCubeShape fiveNoon20Fix5 35 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon20Wires5_0, orbitChoiceValid fiveCubeShape fiveNoon20Fix5 35 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon20OrbitOK5 : ∀ q ∈ fiveNoon20Wires5, orbitChoiceValid fiveCubeShape fiveNoon20Fix5 35 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
