import CardinalityOrbitSortedCheck
import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon8Wires12_0, orbitChoiceSorted fiveCubeShape fiveNoon8Fix12 228 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon8Wires12_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix12 228 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon8Wires12_1, orbitChoiceSorted fiveCubeShape fiveNoon8Fix12 228 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires12_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix12 228 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon8Wires12_2, orbitChoiceSorted fiveCubeShape fiveNoon8Fix12 228 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon8Wires12_2, orbitChoiceValid fiveCubeShape fiveNoon8Fix12 228 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem fiveNoon8OrbitOK12 : ∀ q ∈ fiveNoon8Wires12, orbitChoiceValid fiveCubeShape fiveNoon8Fix12 228 q := by
  intro q h
  simp only [fiveNoon8Wires12, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
