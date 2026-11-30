import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires4_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix4 100 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires4_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix4 100 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon8Wires4_2, orbitChoiceValid fiveCubeShape fiveNoon8Fix4 100 q := by decide +kernel

theorem fiveNoon8OrbitOK4 : ∀ q ∈ fiveNoon8Wires4, orbitChoiceValid fiveCubeShape fiveNoon8Fix4 100 q := by
  intro q h
  simp only [fiveNoon8Wires4, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
