import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree8Wires0_0, orbitChoiceSorted sevenTree8Shape sevenTree8Fix0 67 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree8Wires0_0, orbitChoiceValid sevenTree8Shape sevenTree8Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree8Wires0_1, orbitChoiceSorted sevenTree8Shape sevenTree8Fix0 67 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree8Wires0_1, orbitChoiceValid sevenTree8Shape sevenTree8Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree8Wires0_2, orbitChoiceSorted sevenTree8Shape sevenTree8Fix0 67 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree8Wires0_2, orbitChoiceValid sevenTree8Shape sevenTree8Fix0 67 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sevenTree8OrbitOK0 : ∀ q ∈ sevenTree8Wires0, orbitChoiceValid sevenTree8Shape sevenTree8Fix0 67 q := by
  intro q h
  simp only [sevenTree8Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
