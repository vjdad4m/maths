import CardinalityElevenFiveNoon21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon21Wires29_0, orbitChoiceSorted fiveCubeShape fiveNoon21Fix29 134 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon21Wires29_0, orbitChoiceValid fiveCubeShape fiveNoon21Fix29 134 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon21OrbitOK29 : ∀ q ∈ fiveNoon21Wires29, orbitChoiceValid fiveCubeShape fiveNoon21Fix29 134 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
