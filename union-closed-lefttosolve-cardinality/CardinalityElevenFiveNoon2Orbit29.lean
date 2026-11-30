import CardinalityElevenFiveNoon2Data

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon2Wires29_0, orbitChoiceValid fiveCubeShape fiveNoon2Fix29 162 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon2Wires29_1, orbitChoiceValid fiveCubeShape fiveNoon2Fix29 162 q := by decide +kernel

theorem fiveNoon2OrbitOK29 : ∀ q ∈ fiveNoon2Wires29, orbitChoiceValid fiveCubeShape fiveNoon2Fix29 162 q := by
  intro q h
  simp only [fiveNoon2Wires29, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
