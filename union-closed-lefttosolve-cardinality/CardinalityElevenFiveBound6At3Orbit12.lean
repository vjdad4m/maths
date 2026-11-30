import CardinalityElevenFiveBound6At3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveBoundAt3_6Wires12_0, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveBoundAt3_6Wires12_0, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ fiveBoundAt3_6Wires12_1, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveBoundAt3_6Wires12_1, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ fiveBoundAt3_6Wires12_2, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveBoundAt3_6Wires12_2, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast3 : ∀ q ∈ fiveBoundAt3_6Wires12_3, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveBoundAt3_6Wires12_3, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast3 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast4 : ∀ q ∈ fiveBoundAt3_6Wires12_4, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveBoundAt3_6Wires12_4, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast4 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast5 : ∀ q ∈ fiveBoundAt3_6Wires12_5, orbitChoiceSorted fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveBoundAt3_6Wires12_5, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast5 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem fiveBoundAt3_6OrbitOK12 : ∀ q ∈ fiveBoundAt3_6Wires12, orbitChoiceValid fiveCubeShape fiveBoundAt3_6Fix12 226 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  simp only [fiveBoundAt3_6Wires12, List.mem_append] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h

end UnionClosedBoundary.FiniteMask
