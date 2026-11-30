import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires6_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix6 37 q := by decide +kernel

theorem fiveNoon23OrbitOK6 : ∀ q ∈ fiveNoon23Wires6, orbitChoiceValid fiveCubeShape fiveNoon23Fix6 37 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
