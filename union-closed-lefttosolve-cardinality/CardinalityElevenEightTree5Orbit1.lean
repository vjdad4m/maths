import CardinalityElevenEightTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree5Wires1_0, orbitChoiceSorted eightTree5Shape eightTree5Fix1 97 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree5Wires1_0, orbitChoiceValid eightTree5Shape eightTree5Fix1 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree5Wires1_1, orbitChoiceSorted eightTree5Shape eightTree5Fix1 97 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree5Wires1_1, orbitChoiceValid eightTree5Shape eightTree5Fix1 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree5Wires1_2, orbitChoiceSorted eightTree5Shape eightTree5Fix1 97 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree5Wires1_2, orbitChoiceValid eightTree5Shape eightTree5Fix1 97 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem eightTree5OrbitOK1 : ∀ q ∈ eightTree5Wires1, orbitChoiceValid eightTree5Shape eightTree5Fix1 97 q := by
  intro q h
  simp only [eightTree5Wires1, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
