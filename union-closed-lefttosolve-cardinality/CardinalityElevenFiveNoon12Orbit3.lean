import CardinalityElevenFiveNoon12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon12Wires3_0, orbitChoiceValid fiveCubeShape fiveNoon12Fix3 224 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon12Wires3_1, orbitChoiceValid fiveCubeShape fiveNoon12Fix3 224 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon12Wires3_2, orbitChoiceValid fiveCubeShape fiveNoon12Fix3 224 q := by decide +kernel

theorem fiveNoon12OrbitOK3 : ∀ q ∈ fiveNoon12Wires3, orbitChoiceValid fiveCubeShape fiveNoon12Fix3 224 q := by
  intro q h
  simp only [fiveNoon12Wires3, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
