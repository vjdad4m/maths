import CardinalityElevenEightTree3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ eightTree3Wires18_0, orbitChoiceSorted eightTree3Shape eightTree3Fix18 1282 q := by decide +kernel
private theorem ok0 : ∀ q ∈ eightTree3Wires18_0, orbitChoiceValid eightTree3Shape eightTree3Fix18 1282 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ eightTree3Wires18_1, orbitChoiceSorted eightTree3Shape eightTree3Fix18 1282 q := by decide +kernel
private theorem ok1 : ∀ q ∈ eightTree3Wires18_1, orbitChoiceValid eightTree3Shape eightTree3Fix18 1282 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem eightTree3OrbitOK18 : ∀ q ∈ eightTree3Wires18, orbitChoiceValid eightTree3Shape eightTree3Fix18 1282 q := by
  intro q h
  simp only [eightTree3Wires18, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
