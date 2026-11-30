import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree18Wires3_0, orbitChoiceSorted sixTree18Shape sixTree18Fix3 769 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree18Wires3_0, orbitChoiceValid sixTree18Shape sixTree18Fix3 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree18Wires3_1, orbitChoiceSorted sixTree18Shape sixTree18Fix3 769 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree18Wires3_1, orbitChoiceValid sixTree18Shape sixTree18Fix3 769 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)

theorem sixTree18OrbitOK3 : ∀ q ∈ sixTree18Wires3, orbitChoiceValid sixTree18Shape sixTree18Fix3 769 q := by
  intro q h
  simp only [sixTree18Wires3, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
