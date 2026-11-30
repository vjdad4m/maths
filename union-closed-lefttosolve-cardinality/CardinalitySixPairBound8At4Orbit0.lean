import CardinalitySixPairBound8At4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixPairBoundAt4_8Wires0_0, orbitChoiceSorted sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok0 : ∀ q ∈ sixPairBoundAt4_8Wires0_0, orbitChoiceValid sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ sixPairBoundAt4_8Wires0_1, orbitChoiceSorted sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok1 : ∀ q ∈ sixPairBoundAt4_8Wires0_1, orbitChoiceValid sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ sixPairBoundAt4_8Wires0_2, orbitChoiceSorted sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok2 : ∀ q ∈ sixPairBoundAt4_8Wires0_2, orbitChoiceValid sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem sixPairBoundAt4_8OrbitOK0 : ∀ q ∈ sixPairBoundAt4_8Wires0, orbitChoiceValid sixLargeShape sixPairBoundAt4_8Fix0 194 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  simp only [sixPairBoundAt4_8Wires0, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
