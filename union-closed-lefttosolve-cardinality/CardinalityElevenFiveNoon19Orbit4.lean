import CardinalityElevenFiveNoon19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon19Wires4_0, orbitChoiceSorted fiveCubeShape fiveNoon19Fix4 42 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon19Wires4_0, orbitChoiceValid fiveCubeShape fiveNoon19Fix4 42 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)

theorem fiveNoon19OrbitOK4 : ∀ q ∈ fiveNoon19Wires4, orbitChoiceValid fiveCubeShape fiveNoon19Fix4 42 q := by
  exact ok0

end UnionClosedBoundary.FiniteMask
