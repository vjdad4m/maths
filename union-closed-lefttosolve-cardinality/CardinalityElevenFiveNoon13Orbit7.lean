import CardinalityElevenFiveNoon13Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon13Wires7_0, orbitChoiceSorted fiveCubeShape fiveNoon13Fix7 11 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon13Wires7_0, orbitChoiceValid fiveCubeShape fiveNoon13Fix7 11 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon13OrbitOK7 : ∀ q ∈ fiveNoon13Wires7, orbitChoiceValid fiveCubeShape fiveNoon13Fix7 11 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
