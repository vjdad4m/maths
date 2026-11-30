import CardinalityElevenFiveBound27At3Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private theorem fast0 : ∀ q ∈ fiveBoundAt3_27Wires8_0, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok0 : ∀ q ∈ fiveBoundAt3_27Wires8_0, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast0 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast1 : ∀ q ∈ fiveBoundAt3_27Wires8_1, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok1 : ∀ q ∈ fiveBoundAt3_27Wires8_1, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast1 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast2 : ∀ q ∈ fiveBoundAt3_27Wires8_2, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok2 : ∀ q ∈ fiveBoundAt3_27Wires8_2, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast2 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast3 : ∀ q ∈ fiveBoundAt3_27Wires8_3, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok3 : ∀ q ∈ fiveBoundAt3_27Wires8_3, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast3 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast4 : ∀ q ∈ fiveBoundAt3_27Wires8_4, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok4 : ∀ q ∈ fiveBoundAt3_27Wires8_4, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast4 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast5 : ∀ q ∈ fiveBoundAt3_27Wires8_5, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok5 : ∀ q ∈ fiveBoundAt3_27Wires8_5, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast5 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩
private theorem fast6 : ∀ q ∈ fiveBoundAt3_27Wires8_6, orbitChoiceSorted fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by decide +kernel
private theorem ok6 : ∀ q ∈ fiveBoundAt3_27Wires8_6, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  obtain ⟨chk, bit⟩ := fast6 q h
  exact ⟨orbitChoiceValid_of_sorted _ _ _ _ chk,bit⟩

theorem fiveBoundAt3_27OrbitOK8 : ∀ q ∈ fiveBoundAt3_27Wires8, orbitChoiceValid fiveCubeShape fiveBoundAt3_27Fix8 105 q ∧ rewireFn q.2 (3 : Fin 11) = 3 := by
  intro q h
  simp only [fiveBoundAt3_27Wires8, List.mem_append] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact ok0 q h
  · exact ok1 q h
  · exact ok2 q h
  · exact ok3 q h
  · exact ok4 q h
  · exact ok5 q h
  · exact ok6 q h

end UnionClosedBoundary.FiniteMask
