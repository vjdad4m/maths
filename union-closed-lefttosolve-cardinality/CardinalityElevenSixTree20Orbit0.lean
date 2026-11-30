import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree20Wires0_0, orbitChoiceSorted sixTree20Shape sixTree20Fix0 273 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree20Wires0_0, orbitChoiceValid sixTree20Shape sixTree20Fix0 273 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree20Wires0_1, orbitChoiceSorted sixTree20Shape sixTree20Fix0 273 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree20Wires0_1, orbitChoiceValid sixTree20Shape sixTree20Fix0 273 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree20Wires0_2, orbitChoiceSorted sixTree20Shape sixTree20Fix0 273 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree20Wires0_2, orbitChoiceValid sixTree20Shape sixTree20Fix0 273 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)

theorem sixTree20OrbitOK0 : ∀ q ∈ sixTree20Wires0, orbitChoiceValid sixTree20Shape sixTree20Fix0 273 q := by
  intro q h
  simp only [sixTree20Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
