import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires9_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix9 11 q := by decide +kernel

theorem fiveNoon23OrbitOK9 : ∀ q ∈ fiveNoon23Wires9, orbitChoiceValid fiveCubeShape fiveNoon23Fix9 11 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
