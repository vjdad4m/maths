import CardinalityElevenFiveNoon2Data

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon2Wires4_0, orbitChoiceValid fiveCubeShape fiveNoon2Fix4 98 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon2Wires4_1, orbitChoiceValid fiveCubeShape fiveNoon2Fix4 98 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon2Wires4_2, orbitChoiceValid fiveCubeShape fiveNoon2Fix4 98 q := by decide +kernel

theorem fiveNoon2OrbitOK4 : ∀ q ∈ fiveNoon2Wires4, orbitChoiceValid fiveCubeShape fiveNoon2Fix4 98 q := by
  intro q h
  simp only [fiveNoon2Wires4, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
