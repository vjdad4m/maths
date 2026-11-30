import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_4_0 : ∀ q ∈ lpWires0_4_0, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by decide +kernel
private theorem lpOrbitChunk0_4_1 : ∀ q ∈ lpWires0_4_1, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by decide +kernel
private theorem lpOrbitChunk0_4_2 : ∀ q ∈ lpWires0_4_2, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by decide +kernel
private theorem lpOrbitChunk0_4_3 : ∀ q ∈ lpWires0_4_3, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by decide +kernel
private theorem lpOrbitChunk0_4_4 : ∀ q ∈ lpWires0_4_4, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by decide +kernel
theorem lpOrbitOk0_4 : ∀ q ∈ lpWires0_4, orbitChoiceValid lpShape0 lpAssume0_4 49 q := by
  intro q h
  simp only [lpWires0_4,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk0_4_0 _ h
  · exact lpOrbitChunk0_4_1 _ h
  · exact lpOrbitChunk0_4_2 _ h
  · exact lpOrbitChunk0_4_3 _ h
  · exact lpOrbitChunk0_4_4 _ h

end UnionClosedBoundary.NineMask
