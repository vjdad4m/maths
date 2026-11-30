import CardinalityElevenEightTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree0Wires1_0, orbitChoiceSorted eightTree0Shape eightTree0Fix1 1027 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree0Wires1_0, orbitChoiceValid eightTree0Shape eightTree0Fix1 1027 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree0Wires1_1, orbitChoiceSorted eightTree0Shape eightTree0Fix1 1027 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree0Wires1_1, orbitChoiceValid eightTree0Shape eightTree0Fix1 1027 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ eightTree0Wires1_2, orbitChoiceSorted eightTree0Shape eightTree0Fix1 1027 q := by decide +kernel
private theorem ok2 : ∀ q ∈ eightTree0Wires1_2, orbitChoiceValid eightTree0Shape eightTree0Fix1 1027 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ eightTree0Wires1_3, orbitChoiceSorted eightTree0Shape eightTree0Fix1 1027 q := by decide +kernel
private theorem ok3 : ∀ q ∈ eightTree0Wires1_3, orbitChoiceValid eightTree0Shape eightTree0Fix1 1027 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)

theorem eightTree0OrbitOK1 : ∀ q ∈ eightTree0Wires1, orbitChoiceValid eightTree0Shape eightTree0Fix1 1027 q := by
  intro q h
  simp only [eightTree0Wires1, List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h

end UnionClosedBoundary.FiniteMask
