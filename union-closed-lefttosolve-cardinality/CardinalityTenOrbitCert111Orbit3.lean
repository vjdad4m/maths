import CardinalityTenOrbitCert111Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk111_3_0 : ∀ q ∈ lpWires111_3_0, orbitChoiceValid tenOrbitShape111 lpAssume111_3 200 q := by decide +kernel
private theorem lpOrbitChunk111_3_1 : ∀ q ∈ lpWires111_3_1, orbitChoiceValid tenOrbitShape111 lpAssume111_3 200 q := by decide +kernel
theorem lpOrbitOk111_3 : ∀ q ∈ lpWires111_3, orbitChoiceValid tenOrbitShape111 lpAssume111_3 200 q := by
  intro q h
  simp only [lpWires111_3,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk111_3_0 _ h
  · exact lpOrbitChunk111_3_1 _ h

end UnionClosedBoundary.FiniteMask
