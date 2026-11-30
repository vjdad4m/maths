import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires27_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix27 109 q := by decide +kernel

theorem fiveNoon8OrbitOK27 : ∀ q ∈ fiveNoon8Wires27, orbitChoiceValid fiveCubeShape fiveNoon8Fix27 109 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
