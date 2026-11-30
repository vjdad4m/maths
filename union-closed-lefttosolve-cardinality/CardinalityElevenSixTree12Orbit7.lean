import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree12Wires7_0, orbitChoiceSorted sixTree12Shape sixTree12Fix7 195 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree12Wires7_0, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree12Wires7_1, orbitChoiceSorted sixTree12Shape sixTree12Fix7 195 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree12Wires7_1, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree12Wires7_2, orbitChoiceSorted sixTree12Shape sixTree12Fix7 195 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree12Wires7_2, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sixTree12Wires7_3, orbitChoiceSorted sixTree12Shape sixTree12Fix7 195 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sixTree12Wires7_3, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sixTree12Wires7_4, orbitChoiceSorted sixTree12Shape sixTree12Fix7 195 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sixTree12Wires7_4, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)

theorem sixTree12OrbitOK7 : ∀ q ∈ sixTree12Wires7, orbitChoiceValid sixTree12Shape sixTree12Fix7 195 q := by
  intro q h
  simp only [sixTree12Wires7, List.mem_append] at h
  rcases h with ((((h|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h

end UnionClosedBoundary.FiniteMask
