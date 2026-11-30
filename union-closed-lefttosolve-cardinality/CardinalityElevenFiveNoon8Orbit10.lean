import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires10_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix10 11 q := by decide +kernel

theorem fiveNoon8OrbitOK10 : ∀ q ∈ fiveNoon8Wires10, orbitChoiceValid fiveCubeShape fiveNoon8Fix10 11 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
