import CardinalitySixTripleBound15At4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixTripleBoundAt4_15Wires1_0, orbitChoiceSorted sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok0 : ∀ q ∈ sixTripleBoundAt4_15Wires1_0, orbitChoiceValid sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ sixTripleBoundAt4_15Wires1_1, orbitChoiceSorted sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok1 : ∀ q ∈ sixTripleBoundAt4_15Wires1_1, orbitChoiceValid sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ sixTripleBoundAt4_15Wires1_2, orbitChoiceSorted sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok2 : ∀ q ∈ sixTripleBoundAt4_15Wires1_2, orbitChoiceValid sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem sixTripleBoundAt4_15OrbitOK1 : ∀ q ∈ sixTripleBoundAt4_15Wires1, orbitChoiceValid sixLargeShape sixTripleBoundAt4_15Fix1 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  simp only [sixTripleBoundAt4_15Wires1, List.mem_append] at h
  rcases h with ((h|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h

end UnionClosedBoundary.FiniteMask
