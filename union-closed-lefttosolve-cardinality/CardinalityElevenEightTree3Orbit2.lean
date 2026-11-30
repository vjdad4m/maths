import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires2_0, orbitChoiceSorted eightTree3Shape eightTree3Fix2 769 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires2_0, orbitChoiceValid eightTree3Shape eightTree3Fix2 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree3Wires2_1, orbitChoiceSorted eightTree3Shape eightTree3Fix2 769 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree3Wires2_1, orbitChoiceValid eightTree3Shape eightTree3Fix2 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree3Wires2_2, orbitChoiceSorted eightTree3Shape eightTree3Fix2 769 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree3Wires2_2, orbitChoiceValid eightTree3Shape eightTree3Fix2 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem eightTree3OrbitOK2 : ∀ q ∈ eightTree3Wires2, orbitChoiceValid eightTree3Shape eightTree3Fix2 769 q := by
  intro q h
  simp only [eightTree3Wires2, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
