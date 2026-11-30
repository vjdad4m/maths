import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_9_0 : ∀ q ∈ lpWires0_9_0, orbitChoiceValid lpShape0 lpAssume0_9 84 q := by decide +kernel
private theorem lpOrbitChunk0_9_1 : ∀ q ∈ lpWires0_9_1, orbitChoiceValid lpShape0 lpAssume0_9 84 q := by decide +kernel
theorem lpOrbitOk0_9 : ∀ q ∈ lpWires0_9, orbitChoiceValid lpShape0 lpAssume0_9 84 q := by
  intro q h
  simp only [lpWires0_9,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk0_9_0 _ h
  · exact lpOrbitChunk0_9_1 _ h

end UnionClosedBoundary.NineMask
