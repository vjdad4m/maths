import CardinalityElevenFiveNoon22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon22Wires27_0, orbitChoiceSorted fiveCubeShape fiveNoon22Fix27 137 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon22Wires27_0, orbitChoiceValid fiveCubeShape fiveNoon22Fix27 137 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon22OrbitOK27 : ∀ q ∈ fiveNoon22Wires27, orbitChoiceValid fiveCubeShape fiveNoon22Fix27 137 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
