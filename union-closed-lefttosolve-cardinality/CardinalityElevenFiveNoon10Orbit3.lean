import CardinalityElevenFiveNoon10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveNoon10Wires3_0, orbitChoiceSorted fiveCubeShape fiveNoon10Fix3 35 q := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveNoon10Wires3_0, orbitChoiceValid fiveCubeShape fiveNoon10Fix3 35 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ fiveNoon10Wires3_1, orbitChoiceSorted fiveCubeShape fiveNoon10Fix3 35 q := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveNoon10Wires3_1, orbitChoiceValid fiveCubeShape fiveNoon10Fix3 35 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ fiveNoon10Wires3_2, orbitChoiceSorted fiveCubeShape fiveNoon10Fix3 35 q := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveNoon10Wires3_2, orbitChoiceValid fiveCubeShape fiveNoon10Fix3 35 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem fiveNoon10OrbitOK3 : ∀ q ∈ fiveNoon10Wires3, orbitChoiceValid fiveCubeShape fiveNoon10Fix3 35 q := by
  intro q h
  simp only [fiveNoon10Wires3, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
