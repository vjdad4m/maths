import CardinalityElevenFiveNoon2Data

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon2Wires35_0, orbitChoiceValid fiveCubeShape fiveNoon2Fix35 109 q := by decide +kernel

theorem fiveNoon2OrbitOK35 : ∀ q ∈ fiveNoon2Wires35, orbitChoiceValid fiveCubeShape fiveNoon2Fix35 109 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
