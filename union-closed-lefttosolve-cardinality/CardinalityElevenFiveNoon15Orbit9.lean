import CardinalityElevenFiveNoon15Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon15Wires9_0, orbitChoiceSorted fiveCubeShape fiveNoon15Fix9 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon15Wires9_0, orbitChoiceValid fiveCubeShape fiveNoon15Fix9 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon15OrbitOK9 : ∀ q ∈ fiveNoon15Wires9, orbitChoiceValid fiveCubeShape fiveNoon15Fix9 7 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
