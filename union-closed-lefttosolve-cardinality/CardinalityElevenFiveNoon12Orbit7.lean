import CardinalityElevenFiveNoon12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon12Wires7_0, orbitChoiceValid fiveCubeShape fiveNoon12Fix7 7 q := by decide +kernel

theorem fiveNoon12OrbitOK7 : ∀ q ∈ fiveNoon12Wires7, orbitChoiceValid fiveCubeShape fiveNoon12Fix7 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
