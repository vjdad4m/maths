import CardinalityElevenSixTree17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree17Wires13_0, orbitChoiceSorted sixTree17Shape sixTree17Fix13 391 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree17Wires13_0, orbitChoiceValid sixTree17Shape sixTree17Fix13 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree17Wires13_1, orbitChoiceSorted sixTree17Shape sixTree17Fix13 391 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree17Wires13_1, orbitChoiceValid sixTree17Shape sixTree17Fix13 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree17Wires13_2, orbitChoiceSorted sixTree17Shape sixTree17Fix13 391 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree17Wires13_2, orbitChoiceValid sixTree17Shape sixTree17Fix13 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sixTree17Wires13_3, orbitChoiceSorted sixTree17Shape sixTree17Fix13 391 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sixTree17Wires13_3, orbitChoiceValid sixTree17Shape sixTree17Fix13 391 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)

theorem sixTree17OrbitOK13 : ∀ q ∈ sixTree17Wires13, orbitChoiceValid sixTree17Shape sixTree17Fix13 391 q := by
  intro q h
  simp only [sixTree17Wires13, List.mem_append] at h
  rcases h with (((h|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h

end UnionClosedBoundary.FiniteMask
