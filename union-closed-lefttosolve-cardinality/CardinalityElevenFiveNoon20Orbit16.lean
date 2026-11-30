import CardinalityElevenFiveNoon20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon20Wires16_0, orbitChoiceSorted fiveCubeShape fiveNoon20Fix16 416 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon20Wires16_0, orbitChoiceValid fiveCubeShape fiveNoon20Fix16 416 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon20Wires16_1, orbitChoiceSorted fiveCubeShape fiveNoon20Fix16 416 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon20Wires16_1, orbitChoiceValid fiveCubeShape fiveNoon20Fix16 416 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem fiveNoon20OrbitOK16 : ∀ q ∈ fiveNoon20Wires16, orbitChoiceValid fiveCubeShape fiveNoon20Fix16 416 q := by
  intro q h
  simp only [fiveNoon20Wires16, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
