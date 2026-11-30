import CardinalityElevenFiveNoon22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon22Wires53_0, orbitChoiceSorted fiveCubeShape fiveNoon22Fix53 800 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon22Wires53_0, orbitChoiceValid fiveCubeShape fiveNoon22Fix53 800 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon22Wires53_1, orbitChoiceSorted fiveCubeShape fiveNoon22Fix53 800 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon22Wires53_1, orbitChoiceValid fiveCubeShape fiveNoon22Fix53 800 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem fiveNoon22OrbitOK53 : ∀ q ∈ fiveNoon22Wires53, orbitChoiceValid fiveCubeShape fiveNoon22Fix53 800 q := by
  intro q h
  simp only [fiveNoon22Wires53, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
