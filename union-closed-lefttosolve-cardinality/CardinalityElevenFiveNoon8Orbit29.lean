import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires29_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix29 352 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires29_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix29 352 q := by decide +kernel

theorem fiveNoon8OrbitOK29 : ∀ q ∈ fiveNoon8Wires29, orbitChoiceValid fiveCubeShape fiveNoon8Fix29 352 q := by
  intro q h
  simp only [fiveNoon8Wires29, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
