import CardinalityElevenFiveNoon23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem ok0 : ∀ q ∈ fiveNoon23Wires33_0, orbitChoiceValid fiveCubeShape fiveNoon23Fix33 352 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon23Wires33_1, orbitChoiceValid fiveCubeShape fiveNoon23Fix33 352 q := by decide +kernel

theorem fiveNoon23OrbitOK33 : ∀ q ∈ fiveNoon23Wires33, orbitChoiceValid fiveCubeShape fiveNoon23Fix33 352 q := by
  intro q h
  simp only [fiveNoon23Wires33, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
