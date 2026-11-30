import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_3_0 : ∀ q ∈ lpWires0_3_0, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_1 : ∀ q ∈ lpWires0_3_1, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_2 : ∀ q ∈ lpWires0_3_2, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_3 : ∀ q ∈ lpWires0_3_3, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_4 : ∀ q ∈ lpWires0_3_4, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_5 : ∀ q ∈ lpWires0_3_5, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_6 : ∀ q ∈ lpWires0_3_6, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
private theorem lpOrbitChunk0_3_7 : ∀ q ∈ lpWires0_3_7, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by decide +kernel
theorem lpOrbitOk0_3 : ∀ q ∈ lpWires0_3, orbitChoiceValid lpShape0 lpAssume0_3 51 q := by
  intro q h
  simp only [lpWires0_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk0_3_0 _ h
  · exact lpOrbitChunk0_3_1 _ h
  · exact lpOrbitChunk0_3_2 _ h
  · exact lpOrbitChunk0_3_3 _ h
  · exact lpOrbitChunk0_3_4 _ h
  · exact lpOrbitChunk0_3_5 _ h
  · exact lpOrbitChunk0_3_6 _ h
  · exact lpOrbitChunk0_3_7 _ h

end UnionClosedBoundary.NineMask
