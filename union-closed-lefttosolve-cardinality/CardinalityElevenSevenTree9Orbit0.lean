import CardinalityElevenSevenTree9Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sevenTree9Wires0_0, orbitChoiceSorted sevenTree9Shape sevenTree9Fix0 259 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sevenTree9Wires0_0, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sevenTree9Wires0_1, orbitChoiceSorted sevenTree9Shape sevenTree9Fix0 259 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sevenTree9Wires0_1, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sevenTree9Wires0_2, orbitChoiceSorted sevenTree9Shape sevenTree9Fix0 259 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sevenTree9Wires0_2, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sevenTree9Wires0_3, orbitChoiceSorted sevenTree9Shape sevenTree9Fix0 259 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sevenTree9Wires0_3, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sevenTree9Wires0_4, orbitChoiceSorted sevenTree9Shape sevenTree9Fix0 259 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sevenTree9Wires0_4, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem sevenTree9OrbitOK0 : ∀ q ∈ sevenTree9Wires0, orbitChoiceValid sevenTree9Shape sevenTree9Fix0 259 q := by
  intro q h
  simp only [sevenTree9Wires0, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
