import CardinalityElevenSixTree18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTree18Wires10_0, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTree18Wires10_0, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast0 q h)
private theorem fast1 : ∀ q ∈ sixTree18Wires10_1, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTree18Wires10_1, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast1 q h)
private theorem fast2 : ∀ q ∈ sixTree18Wires10_2, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTree18Wires10_2, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast2 q h)
private theorem fast3 : ∀ q ∈ sixTree18Wires10_3, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok3 : ∀ q ∈ sixTree18Wires10_3, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast3 q h)
private theorem fast4 : ∀ q ∈ sixTree18Wires10_4, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok4 : ∀ q ∈ sixTree18Wires10_4, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast4 q h)
private theorem fast5 : ∀ q ∈ sixTree18Wires10_5, orbitChoiceSorted sixTree18Shape sixTree18Fix10 291 q := by decide +kernel
private theorem ok5 : ∀ q ∈ sixTree18Wires10_5, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  exact orbitChoiceValid_of_sorted _ _ _ _ (fast5 q h)

theorem sixTree18OrbitOK10 : ∀ q ∈ sixTree18Wires10, orbitChoiceValid sixTree18Shape sixTree18Fix10 291 q := by
  intro q h
  simp only [sixTree18Wires10, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
