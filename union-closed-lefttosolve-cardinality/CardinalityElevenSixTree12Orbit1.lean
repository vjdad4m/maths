import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree12Wires1_0, orbitChoiceSorted sixTree12Shape sixTree12Fix1 193 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree12Wires1_0, orbitChoiceValid sixTree12Shape sixTree12Fix1 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree12Wires1_1, orbitChoiceSorted sixTree12Shape sixTree12Fix1 193 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree12Wires1_1, orbitChoiceValid sixTree12Shape sixTree12Fix1 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree12Wires1_2, orbitChoiceSorted sixTree12Shape sixTree12Fix1 193 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree12Wires1_2, orbitChoiceValid sixTree12Shape sixTree12Fix1 193 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree12OrbitOK1 : ∀ q ∈ sixTree12Wires1, orbitChoiceValid sixTree12Shape sixTree12Fix1 193 q := by
  intro q h
  simp only [sixTree12Wires1, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
