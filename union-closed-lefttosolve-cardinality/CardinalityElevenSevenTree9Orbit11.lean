import CardinalityElevenSevenTree9Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree9Wires11_0, orbitChoiceSorted sevenTree9Shape sevenTree9Fix11 771 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree9Wires11_0, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree9Wires11_1, orbitChoiceSorted sevenTree9Shape sevenTree9Fix11 771 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree9Wires11_1, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree9Wires11_2, orbitChoiceSorted sevenTree9Shape sevenTree9Fix11 771 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree9Wires11_2, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sevenTree9Wires11_3, orbitChoiceSorted sevenTree9Shape sevenTree9Fix11 771 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sevenTree9Wires11_3, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sevenTree9Wires11_4, orbitChoiceSorted sevenTree9Shape sevenTree9Fix11 771 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sevenTree9Wires11_4, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem sevenTree9OrbitOK11 : ∀ q ∈ sevenTree9Wires11, orbitChoiceValid sevenTree9Shape sevenTree9Fix11 771 q := by
  intro q h
  simp only [sevenTree9Wires11, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
