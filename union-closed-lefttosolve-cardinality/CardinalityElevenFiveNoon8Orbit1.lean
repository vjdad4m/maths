import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires1_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires1_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon8Wires1_2, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveNoon8Wires1_3, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveNoon8Wires1_4, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveNoon8Wires1_5, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by decide +kernel

theorem fiveNoon8OrbitOK1 : ∀ q ∈ fiveNoon8Wires1, orbitChoiceValid fiveCubeShape fiveNoon8Fix1 225 q := by
  intro q h
  simp only [fiveNoon8Wires1, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
