import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_8_0 : ∀ q ∈ lpWires0_8_0, orbitChoiceValid lpShape0 lpAssume0_8 213 q := by decide +kernel
private theorem lpOrbitChunk0_8_1 : ∀ q ∈ lpWires0_8_1, orbitChoiceValid lpShape0 lpAssume0_8 213 q := by decide +kernel
private theorem lpOrbitChunk0_8_2 : ∀ q ∈ lpWires0_8_2, orbitChoiceValid lpShape0 lpAssume0_8 213 q := by decide +kernel
theorem lpOrbitOk0_8 : ∀ q ∈ lpWires0_8, orbitChoiceValid lpShape0 lpAssume0_8 213 q := by
  intro q h
  simp only [lpWires0_8,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk0_8_0 _ h
  · exact lpOrbitChunk0_8_1 _ h
  · exact lpOrbitChunk0_8_2 _ h

end UnionClosedBoundary.NineMask
