import CardinalityTenOrbitCert215Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk215_4_0 : ∀ q ∈ lpWires215_4_0, orbitChoiceValid tenOrbitShape215 lpAssume215_4 76 q := by decide +kernel
private theorem lpOrbitChunk215_4_1 : ∀ q ∈ lpWires215_4_1, orbitChoiceValid tenOrbitShape215 lpAssume215_4 76 q := by decide +kernel
theorem lpOrbitOk215_4 : ∀ q ∈ lpWires215_4, orbitChoiceValid tenOrbitShape215 lpAssume215_4 76 q := by
  intro q h
  simp only [lpWires215_4,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk215_4_0 _ h
  · exact lpOrbitChunk215_4_1 _ h

end UnionClosedBoundary.FiniteMask
