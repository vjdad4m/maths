import CardinalityTenOrbitCert215Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk215_3_0 : ∀ q ∈ lpWires215_3_0, orbitChoiceValid tenOrbitShape215 lpAssume215_3 197 q := by decide +kernel
private theorem lpOrbitChunk215_3_1 : ∀ q ∈ lpWires215_3_1, orbitChoiceValid tenOrbitShape215 lpAssume215_3 197 q := by decide +kernel
private theorem lpOrbitChunk215_3_2 : ∀ q ∈ lpWires215_3_2, orbitChoiceValid tenOrbitShape215 lpAssume215_3 197 q := by decide +kernel
theorem lpOrbitOk215_3 : ∀ q ∈ lpWires215_3, orbitChoiceValid tenOrbitShape215 lpAssume215_3 197 q := by
  intro q h
  simp only [lpWires215_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk215_3_0 _ h
  · exact lpOrbitChunk215_3_1 _ h
  · exact lpOrbitChunk215_3_2 _ h

end UnionClosedBoundary.FiniteMask
