import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree2Wires4_0, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree2Wires4_0, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree2Wires4_1, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree2Wires4_1, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree2Wires4_2, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree2Wires4_2, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sixTree2Wires4_3, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sixTree2Wires4_3, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sixTree2Wires4_4, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sixTree2Wires4_4, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ sixTree2Wires4_5, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok5 : ∀ q ∈ sixTree2Wires4_5, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ sixTree2Wires4_6, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok6 : ∀ q ∈ sixTree2Wires4_6, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)
private theorem fast7 : ∀ q ∈ sixTree2Wires4_7, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok7 : ∀ q ∈ sixTree2Wires4_7, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast7 q h)
private theorem fast8 : ∀ q ∈ sixTree2Wires4_8, orbitChoiceSorted sixTree2Shape sixTree2Fix4 263 q := by decide +kernel
private theorem ok8 : ∀ q ∈ sixTree2Wires4_8, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast8 q h)

theorem sixTree2OrbitOK4 : ∀ q ∈ sixTree2Wires4, orbitChoiceValid sixTree2Shape sixTree2Fix4 263 q := by
  intro q h
  simp only [sixTree2Wires4, List.mem_append] at h
  rcases h with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h
  · exact ok7 q h
  · exact ok8 q h

end UnionClosedBoundary.FiniteMask
