import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree12Wires16_0, orbitChoiceSorted sixTree12Shape sixTree12Fix16 133 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree12Wires16_0, orbitChoiceValid sixTree12Shape sixTree12Fix16 133 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree12Wires16_1, orbitChoiceSorted sixTree12Shape sixTree12Fix16 133 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree12Wires16_1, orbitChoiceValid sixTree12Shape sixTree12Fix16 133 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sixTree12OrbitOK16 : ∀ q ∈ sixTree12Wires16, orbitChoiceValid sixTree12Shape sixTree12Fix16 133 q := by
  intro q h
  simp only [sixTree12Wires16, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
