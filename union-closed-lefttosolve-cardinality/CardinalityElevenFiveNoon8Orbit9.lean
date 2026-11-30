import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires9_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix9 7 q := by decide +kernel

theorem fiveNoon8OrbitOK9 : ∀ q ∈ fiveNoon8Wires9, orbitChoiceValid fiveCubeShape fiveNoon8Fix9 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
