import CardinalityElevenSevenTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree10Wires2_0, orbitChoiceSorted sevenTree10Shape sevenTree10Fix2 7 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree10Wires2_0, orbitChoiceValid sevenTree10Shape sevenTree10Fix2 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree10Wires2_1, orbitChoiceSorted sevenTree10Shape sevenTree10Fix2 7 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree10Wires2_1, orbitChoiceValid sevenTree10Shape sevenTree10Fix2 7 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sevenTree10OrbitOK2 : ∀ q ∈ sevenTree10Wires2, orbitChoiceValid sevenTree10Shape sevenTree10Fix2 7 q := by
  intro q h
  simp only [sevenTree10Wires2, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
