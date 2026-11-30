import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires31_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix31 109 q := by decide +kernel

theorem fiveNoon23OrbitOK31 : ∀ q ∈ fiveNoon23Wires31, orbitChoiceValid fiveCubeShape fiveNoon23Fix31 109 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
