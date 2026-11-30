import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires36_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix36 225 q := by decide +kernel

theorem fiveNoon8OrbitOK36 : ∀ q ∈ fiveNoon8Wires36, orbitChoiceValid fiveCubeShape fiveNoon8Fix36 225 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
