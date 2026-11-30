import CardinalitySixDeepBound11At4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ sixDeepBoundAt4_11Wires0_0, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok0 : ∀ q ∈ sixDeepBoundAt4_11Wires0_0, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ sixDeepBoundAt4_11Wires0_1, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok1 : ∀ q ∈ sixDeepBoundAt4_11Wires0_1, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ sixDeepBoundAt4_11Wires0_2, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok2 : ∀ q ∈ sixDeepBoundAt4_11Wires0_2, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast3 : ∀ q ∈ sixDeepBoundAt4_11Wires0_3, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok3 : ∀ q ∈ sixDeepBoundAt4_11Wires0_3, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast3 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast4 : ∀ q ∈ sixDeepBoundAt4_11Wires0_4, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok4 : ∀ q ∈ sixDeepBoundAt4_11Wires0_4, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast4 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast5 : ∀ q ∈ sixDeepBoundAt4_11Wires0_5, orbitChoiceSorted sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by decide +kernel
private theorem ok5 : ∀ q ∈ sixDeepBoundAt4_11Wires0_5, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast5 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem sixDeepBoundAt4_11OrbitOK0 : ∀ q ∈ sixDeepBoundAt4_11Wires0, orbitChoiceValid sixLargeShape sixDeepBoundAt4_11Fix0 193 q ∧ rewireFn q.2 (4 : Fin 11) = 4 := by
  intro q h
  simp only [sixDeepBoundAt4_11Wires0, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
