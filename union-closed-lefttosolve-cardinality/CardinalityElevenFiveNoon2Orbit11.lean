import CardinalityElevenFiveNoon2Data

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon2Wires11_0, orbitChoiceValid fiveCubeShape fiveNoon2Fix11 14 q := by decide +kernel

theorem fiveNoon2OrbitOK11 : ∀ q ∈ fiveNoon2Wires11, orbitChoiceValid fiveCubeShape fiveNoon2Fix11 14 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
