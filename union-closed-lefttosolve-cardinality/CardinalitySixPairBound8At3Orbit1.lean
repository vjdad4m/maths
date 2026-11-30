import CardinalitySixPairBound8At3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixPairBoundAt3_8Wires1_0, orbitChoiceSorted sixLargeShape sixPairBoundAt3_8Fix1 67 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok0 : ∀ q ∈ sixPairBoundAt3_8Wires1_0, orbitChoiceValid sixLargeShape sixPairBoundAt3_8Fix1 67 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ sixPairBoundAt3_8Wires1_1, orbitChoiceSorted sixLargeShape sixPairBoundAt3_8Fix1 67 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok1 : ∀ q ∈ sixPairBoundAt3_8Wires1_1, orbitChoiceValid sixLargeShape sixPairBoundAt3_8Fix1 67 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem sixPairBoundAt3_8OrbitOK1 : ∀ q ∈ sixPairBoundAt3_8Wires1, orbitChoiceValid sixLargeShape sixPairBoundAt3_8Fix1 67 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  simp only [sixPairBoundAt3_8Wires1, List.mem_append] at h
  rcases h with (h|h)
  · exact ok0 q h
  · exact ok1 q h

end UnionClosedBoundary.FiniteMask
