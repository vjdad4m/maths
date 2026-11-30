import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires13_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix13 236 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon23Wires13_1, orbitChoiceValid fiveCubeShape fiveNoon23Fix13 236 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon23Wires13_2, orbitChoiceValid fiveCubeShape fiveNoon23Fix13 236 q := by decide +kernel

theorem fiveNoon23OrbitOK13 : ∀ q ∈ fiveNoon23Wires13, orbitChoiceValid fiveCubeShape fiveNoon23Fix13 236 q := by
  intro q h
  simp only [fiveNoon23Wires13, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
