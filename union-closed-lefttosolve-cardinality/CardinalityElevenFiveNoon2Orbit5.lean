import CardinalityElevenFiveNoon2Data

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon2Wires5_0, orbitChoiceValid fiveCubeShape fiveNoon2Fix5 35 q := by decide +kernel

theorem fiveNoon2OrbitOK5 : ∀ q ∈ fiveNoon2Wires5, orbitChoiceValid fiveCubeShape fiveNoon2Fix5 35 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
