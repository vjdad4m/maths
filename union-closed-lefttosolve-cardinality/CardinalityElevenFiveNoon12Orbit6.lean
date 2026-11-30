import CardinalityElevenFiveNoon12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon12Wires6_0, orbitChoiceValid fiveCubeShape fiveNoon12Fix6 35 q := by decide +kernel

theorem fiveNoon12OrbitOK6 : ∀ q ∈ fiveNoon12Wires6, orbitChoiceValid fiveCubeShape fiveNoon12Fix6 35 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
