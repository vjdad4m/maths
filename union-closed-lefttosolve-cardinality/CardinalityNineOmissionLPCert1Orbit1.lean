import CardinalityNineOmissionLPCert1Data

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_1_0 : ∀ q ∈ lpWires1_1_0, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by decide +kernel
private theorem lpOrbitChunk1_1_1 : ∀ q ∈ lpWires1_1_1, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by decide +kernel
private theorem lpOrbitChunk1_1_2 : ∀ q ∈ lpWires1_1_2, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by decide +kernel
private theorem lpOrbitChunk1_1_3 : ∀ q ∈ lpWires1_1_3, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by decide +kernel
private theorem lpOrbitChunk1_1_4 : ∀ q ∈ lpWires1_1_4, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by decide +kernel
theorem lpOrbitOk1_1 : ∀ q ∈ lpWires1_1, orbitChoiceValid lpShape1 lpAssume1_1 7 q := by
  intro q h
  simp only [lpWires1_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk1_1_0 _ h
  · exact lpOrbitChunk1_1_1 _ h
  · exact lpOrbitChunk1_1_2 _ h
  · exact lpOrbitChunk1_1_3 _ h
  · exact lpOrbitChunk1_1_4 _ h

end UnionClosedBoundary.NineMask
