import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree2Wires0_0, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree2Wires0_0, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree2Wires0_1, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree2Wires0_1, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree2Wires0_2, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree2Wires0_2, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sixTree2Wires0_3, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sixTree2Wires0_3, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sixTree2Wires0_4, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sixTree2Wires0_4, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ sixTree2Wires0_5, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok5 : ∀ q ∈ sixTree2Wires0_5, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)
private theorem fast6 : ∀ q ∈ sixTree2Wires0_6, orbitChoiceSorted sixTree2Shape sixTree2Fix0 259 q := by decide +kernel
private theorem ok6 : ∀ q ∈ sixTree2Wires0_6, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast6 q h)

theorem sixTree2OrbitOK0 : ∀ q ∈ sixTree2Wires0, orbitChoiceValid sixTree2Shape sixTree2Fix0 259 q := by
  intro q h
  simp only [sixTree2Wires0, List.mem_append] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h

end UnionClosedBoundary.FiniteMask
