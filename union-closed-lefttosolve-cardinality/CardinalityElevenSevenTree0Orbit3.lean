import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree0Wires3_0, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree0Wires3_0, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree0Wires3_1, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree0Wires3_1, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree0Wires3_2, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree0Wires3_2, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sevenTree0Wires3_3, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sevenTree0Wires3_3, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sevenTree0Wires3_4, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sevenTree0Wires3_4, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ sevenTree0Wires3_5, orbitChoiceSorted sevenTree0Shape sevenTree0Fix3 387 q := by decide +kernel
private theorem ok5 : ∀ q ∈ sevenTree0Wires3_5, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem sevenTree0OrbitOK3 : ∀ q ∈ sevenTree0Wires3, orbitChoiceValid sevenTree0Shape sevenTree0Fix3 387 q := by
  intro q h
  simp only [sevenTree0Wires3, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
