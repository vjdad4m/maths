import CardinalityElevenFiveNoon22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon22Wires33_0, orbitChoiceSorted fiveCubeShape fiveNoon22Fix33 896 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon22Wires33_0, orbitChoiceValid fiveCubeShape fiveNoon22Fix33 896 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon22OrbitOK33 : ∀ q ∈ fiveNoon22Wires33, orbitChoiceValid fiveCubeShape fiveNoon22Fix33 896 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
