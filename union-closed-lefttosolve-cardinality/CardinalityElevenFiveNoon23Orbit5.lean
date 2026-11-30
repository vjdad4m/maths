import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires5_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix5 35 q := by decide +kernel

theorem fiveNoon23OrbitOK5 : ∀ q ∈ fiveNoon23Wires5, orbitChoiceValid fiveCubeShape fiveNoon23Fix5 35 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
