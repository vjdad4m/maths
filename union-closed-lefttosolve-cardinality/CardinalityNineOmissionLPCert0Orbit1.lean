import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_1_0 : ∀ q ∈ lpWires0_1_0, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_1 : ∀ q ∈ lpWires0_1_1, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_2 : ∀ q ∈ lpWires0_1_2, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_3 : ∀ q ∈ lpWires0_1_3, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_4 : ∀ q ∈ lpWires0_1_4, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_5 : ∀ q ∈ lpWires0_1_5, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_6 : ∀ q ∈ lpWires0_1_6, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_7 : ∀ q ∈ lpWires0_1_7, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_8 : ∀ q ∈ lpWires0_1_8, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_9 : ∀ q ∈ lpWires0_1_9, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_10 : ∀ q ∈ lpWires0_1_10, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_11 : ∀ q ∈ lpWires0_1_11, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_12 : ∀ q ∈ lpWires0_1_12, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_13 : ∀ q ∈ lpWires0_1_13, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_14 : ∀ q ∈ lpWires0_1_14, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
private theorem lpOrbitChunk0_1_15 : ∀ q ∈ lpWires0_1_15, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by decide +kernel
theorem lpOrbitOk0_1 : ∀ q ∈ lpWires0_1, orbitChoiceValid lpShape0 lpAssume0_1 15 q := by
  intro q h
  simp only [lpWires0_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk0_1_0 _ h
  · exact lpOrbitChunk0_1_1 _ h
  · exact lpOrbitChunk0_1_2 _ h
  · exact lpOrbitChunk0_1_3 _ h
  · exact lpOrbitChunk0_1_4 _ h
  · exact lpOrbitChunk0_1_5 _ h
  · exact lpOrbitChunk0_1_6 _ h
  · exact lpOrbitChunk0_1_7 _ h
  · exact lpOrbitChunk0_1_8 _ h
  · exact lpOrbitChunk0_1_9 _ h
  · exact lpOrbitChunk0_1_10 _ h
  · exact lpOrbitChunk0_1_11 _ h
  · exact lpOrbitChunk0_1_12 _ h
  · exact lpOrbitChunk0_1_13 _ h
  · exact lpOrbitChunk0_1_14 _ h
  · exact lpOrbitChunk0_1_15 _ h

end UnionClosedBoundary.NineMask
