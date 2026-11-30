import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree0Wires6_0, orbitChoiceSorted sevenTree0Shape sevenTree0Fix6 27 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree0Wires6_0, orbitChoiceValid sevenTree0Shape sevenTree0Fix6 27 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree0Wires6_1, orbitChoiceSorted sevenTree0Shape sevenTree0Fix6 27 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree0Wires6_1, orbitChoiceValid sevenTree0Shape sevenTree0Fix6 27 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree0Wires6_2, orbitChoiceSorted sevenTree0Shape sevenTree0Fix6 27 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree0Wires6_2, orbitChoiceValid sevenTree0Shape sevenTree0Fix6 27 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sevenTree0OrbitOK6 : ∀ q ∈ sevenTree0Wires6, orbitChoiceValid sevenTree0Shape sevenTree0Fix6 27 q := by
  intro q h
  simp only [sevenTree0Wires6, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
