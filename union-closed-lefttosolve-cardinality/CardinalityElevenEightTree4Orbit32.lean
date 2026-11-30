import CardinalityElevenEightTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree4Wires32_0, orbitChoiceSorted eightTree4Shape eightTree4Fix32 13 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree4Wires32_0, orbitChoiceValid eightTree4Shape eightTree4Fix32 13 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree4Wires32_1, orbitChoiceSorted eightTree4Shape eightTree4Fix32 13 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree4Wires32_1, orbitChoiceValid eightTree4Shape eightTree4Fix32 13 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem eightTree4OrbitOK32 : ∀ q ∈ eightTree4Wires32, orbitChoiceValid eightTree4Shape eightTree4Fix32 13 q := by
  intro q h
  simp only [eightTree4Wires32, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
