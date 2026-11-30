import CardinalityTenOrbitCert215Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk215_1_0 : ∀ q ∈ lpWires215_1_0, orbitChoiceValid tenOrbitShape215 lpAssume215_1 196 q := by decide +kernel
private theorem lpOrbitChunk215_1_1 : ∀ q ∈ lpWires215_1_1, orbitChoiceValid tenOrbitShape215 lpAssume215_1 196 q := by decide +kernel
private theorem lpOrbitChunk215_1_2 : ∀ q ∈ lpWires215_1_2, orbitChoiceValid tenOrbitShape215 lpAssume215_1 196 q := by decide +kernel
theorem lpOrbitOk215_1 : ∀ q ∈ lpWires215_1, orbitChoiceValid tenOrbitShape215 lpAssume215_1 196 q := by
  intro q h
  simp only [lpWires215_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk215_1_0 _ h
  · exact lpOrbitChunk215_1_1 _ h
  · exact lpOrbitChunk215_1_2 _ h

end UnionClosedBoundary.FiniteMask
