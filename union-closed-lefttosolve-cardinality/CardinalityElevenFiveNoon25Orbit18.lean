import CardinalityElevenFiveNoon25Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon25Wires18_0, orbitChoiceSorted fiveCubeShape fiveNoon25Fix18 800 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon25Wires18_0, orbitChoiceValid fiveCubeShape fiveNoon25Fix18 800 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon25Wires18_1, orbitChoiceSorted fiveCubeShape fiveNoon25Fix18 800 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon25Wires18_1, orbitChoiceValid fiveCubeShape fiveNoon25Fix18 800 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem fiveNoon25OrbitOK18 : ∀ q ∈ fiveNoon25Wires18, orbitChoiceValid fiveCubeShape fiveNoon25Fix18 800 q := by
  intro q h
  simp only [fiveNoon25Wires18, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
