import CardinalityElevenFiveNoon25Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon25Wires0_0, orbitChoiceSorted fiveCubeShape fiveNoon25Fix0 97 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon25Wires0_0, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon25Wires0_1, orbitChoiceSorted fiveCubeShape fiveNoon25Fix0 97 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon25Wires0_1, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon25Wires0_2, orbitChoiceSorted fiveCubeShape fiveNoon25Fix0 97 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon25Wires0_2, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ fiveNoon25Wires0_3, orbitChoiceSorted fiveCubeShape fiveNoon25Fix0 97 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveNoon25Wires0_3, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ fiveNoon25Wires0_4, orbitChoiceSorted fiveCubeShape fiveNoon25Fix0 97 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveNoon25Wires0_4, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem fiveNoon25OrbitOK0 : ∀ q ∈ fiveNoon25Wires0, orbitChoiceValid fiveCubeShape fiveNoon25Fix0 97 q := by
  intro q h
  simp only [fiveNoon25Wires0, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
