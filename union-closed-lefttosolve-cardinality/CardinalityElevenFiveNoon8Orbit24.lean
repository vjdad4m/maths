import CardinalityElevenFiveNoon8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon8Wires24_0, orbitChoiceValid fiveCubeShape fiveNoon8Fix24 416 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon8Wires24_1, orbitChoiceValid fiveCubeShape fiveNoon8Fix24 416 q := by decide +kernel

theorem fiveNoon8OrbitOK24 : ∀ q ∈ fiveNoon8Wires24, orbitChoiceValid fiveCubeShape fiveNoon8Fix24 416 q := by
  intro q h
  simp only [fiveNoon8Wires24, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
