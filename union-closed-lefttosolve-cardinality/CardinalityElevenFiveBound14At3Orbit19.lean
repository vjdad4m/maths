import CardinalityElevenFiveBound14At3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveBoundAt3_14Wires19_0, orbitChoiceSorted fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveBoundAt3_14Wires19_0, orbitChoiceValid fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ fiveBoundAt3_14Wires19_1, orbitChoiceSorted fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveBoundAt3_14Wires19_1, orbitChoiceValid fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ fiveBoundAt3_14Wires19_2, orbitChoiceSorted fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveBoundAt3_14Wires19_2, orbitChoiceValid fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem fiveBoundAt3_14OrbitOK19 : ∀ q ∈ fiveBoundAt3_14Wires19, orbitChoiceValid fiveCubeShape fiveBoundAt3_14Fix19 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  simp only [fiveBoundAt3_14Wires19, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
