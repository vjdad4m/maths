import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires2_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires2_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon8Wires2_2, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveNoon8Wires2_3, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveNoon8Wires2_4, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by decide +kernel

theorem fiveNoon8OrbitOK2 : ∀ q ∈ fiveNoon8Wires2, orbitChoiceValid fiveCubeShape fiveNoon8Fix2 109 q := by
  intro q h
  simp only [fiveNoon8Wires2, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
