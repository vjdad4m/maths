import CardinalityElevenFiveNoon17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon17Wires25_0, orbitChoiceSorted fiveCubeShape fiveNoon17Fix25 386 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon17Wires25_0, orbitChoiceValid fiveCubeShape fiveNoon17Fix25 386 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon17OrbitOK25 : ∀ q ∈ fiveNoon17Wires25, orbitChoiceValid fiveCubeShape fiveNoon17Fix25 386 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
