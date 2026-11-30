import CardinalityElevenFiveNoon16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon16Wires0_0, orbitChoiceSorted fiveCubeShape fiveNoon16Fix0 97 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon16Wires0_0, orbitChoiceValid fiveCubeShape fiveNoon16Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon16Wires0_1, orbitChoiceSorted fiveCubeShape fiveNoon16Fix0 97 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon16Wires0_1, orbitChoiceValid fiveCubeShape fiveNoon16Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon16Wires0_2, orbitChoiceSorted fiveCubeShape fiveNoon16Fix0 97 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon16Wires0_2, orbitChoiceValid fiveCubeShape fiveNoon16Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem fiveNoon16OrbitOK0 : ∀ q ∈ fiveNoon16Wires0, orbitChoiceValid fiveCubeShape fiveNoon16Fix0 97 q := by
  intro q h
  simp only [fiveNoon16Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
