import CardinalityTenOrbitCert321Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk321_1_0 : ∀ q ∈ lpWires321_1_0, orbitChoiceValid tenOrbitShape321 lpAssume321_1 56 q := by decide +kernel
private theorem lpOrbitChunk321_1_1 : ∀ q ∈ lpWires321_1_1, orbitChoiceValid tenOrbitShape321 lpAssume321_1 56 q := by decide +kernel
theorem lpOrbitOk321_1 : ∀ q ∈ lpWires321_1, orbitChoiceValid tenOrbitShape321 lpAssume321_1 56 q := by
  intro q h
  simp only [lpWires321_1,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk321_1_0 _ h
  · exact lpOrbitChunk321_1_1 _ h

end UnionClosedBoundary.FiniteMask
