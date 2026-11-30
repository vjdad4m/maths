import CardinalityElevenFiveNoon17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon17Wires10_0, orbitChoiceSorted fiveCubeShape fiveNoon17Fix10 14 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon17Wires10_0, orbitChoiceValid fiveCubeShape fiveNoon17Fix10 14 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon17OrbitOK10 : ∀ q ∈ fiveNoon17Wires10, orbitChoiceValid fiveCubeShape fiveNoon17Fix10 14 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
