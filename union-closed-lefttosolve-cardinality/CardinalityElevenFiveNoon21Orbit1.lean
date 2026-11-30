import CardinalityElevenFiveNoon21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon21Wires1_0, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon21Wires1_0, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon21Wires1_1, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon21Wires1_1, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon21Wires1_2, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon21Wires1_2, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ fiveNoon21Wires1_3, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveNoon21Wires1_3, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ fiveNoon21Wires1_4, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveNoon21Wires1_4, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ fiveNoon21Wires1_5, orbitChoiceSorted fiveCubeShape fiveNoon21Fix1 225 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveNoon21Wires1_5, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem fiveNoon21OrbitOK1 : ∀ q ∈ fiveNoon21Wires1, orbitChoiceValid fiveCubeShape fiveNoon21Fix1 225 q := by
  intro q h
  simp only [fiveNoon21Wires1, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
