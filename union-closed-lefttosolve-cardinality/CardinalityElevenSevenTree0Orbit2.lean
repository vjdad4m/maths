import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree0Wires2_0, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree0Wires2_0, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree0Wires2_1, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree0Wires2_1, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree0Wires2_2, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree0Wires2_2, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sevenTree0Wires2_3, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sevenTree0Wires2_3, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sevenTree0Wires2_4, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sevenTree0Wires2_4, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ sevenTree0Wires2_5, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok5 : ∀ q ∈ sevenTree0Wires2_5, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ sevenTree0Wires2_6, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok6 : ∀ q ∈ sevenTree0Wires2_6, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ sevenTree0Wires2_7, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok7 : ∀ q ∈ sevenTree0Wires2_7, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)
private theorem fast8 : ∀ q ∈ sevenTree0Wires2_8, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok8 : ∀ q ∈ sevenTree0Wires2_8, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast8 q h)
private theorem fast9 : ∀ q ∈ sevenTree0Wires2_9, orbitChoiceSorted sevenTree0Shape sevenTree0Fix2 391 q := by decide +kernel
private theorem ok9 : ∀ q ∈ sevenTree0Wires2_9, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast9 q h)

theorem sevenTree0OrbitOK2 : ∀ q ∈ sevenTree0Wires2, orbitChoiceValid sevenTree0Shape sevenTree0Fix2 391 q := by
  intro q h
  simp only [sevenTree0Wires2, List.mem_append] at h
  rcases h with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h
  · exact ok8 q h
  · exact ok9 q h

end UnionClosedBoundary.FiniteMask
