import CardinalityNineOmissionLPCert0Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk0_7_0 : ∀ q ∈ lpWires0_7_0, orbitChoiceValid lpShape0 lpAssume0_7 85 q := by decide +kernel
private theorem lpOrbitChunk0_7_1 : ∀ q ∈ lpWires0_7_1, orbitChoiceValid lpShape0 lpAssume0_7 85 q := by decide +kernel
private theorem lpOrbitChunk0_7_2 : ∀ q ∈ lpWires0_7_2, orbitChoiceValid lpShape0 lpAssume0_7 85 q := by decide +kernel
theorem lpOrbitOk0_7 : ∀ q ∈ lpWires0_7, orbitChoiceValid lpShape0 lpAssume0_7 85 q := by
  intro q h
  simp only [lpWires0_7,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk0_7_0 _ h
  · exact lpOrbitChunk0_7_1 _ h
  · exact lpOrbitChunk0_7_2 _ h

end UnionClosedBoundary.NineMask
