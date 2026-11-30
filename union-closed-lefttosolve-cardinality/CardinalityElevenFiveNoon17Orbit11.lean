import CardinalityElevenFiveNoon17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon17Wires11_0, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon17Wires11_0, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon17Wires11_1, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon17Wires11_1, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon17Wires11_2, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon17Wires11_2, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ fiveNoon17Wires11_3, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveNoon17Wires11_3, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ fiveNoon17Wires11_4, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveNoon17Wires11_4, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ fiveNoon17Wires11_5, orbitChoiceSorted fiveCubeShape fiveNoon17Fix11 226 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveNoon17Wires11_5, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem fiveNoon17OrbitOK11 : ∀ q ∈ fiveNoon17Wires11, orbitChoiceValid fiveCubeShape fiveNoon17Fix11 226 q := by
  intro q h
  simp only [fiveNoon17Wires11, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
