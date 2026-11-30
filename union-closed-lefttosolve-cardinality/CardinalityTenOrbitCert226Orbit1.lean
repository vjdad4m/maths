import CardinalityTenOrbitCert226Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk226_1_0 : ∀ q ∈ lpWires226_1_0, orbitChoiceValid tenOrbitShape226 lpAssume226_1 28 q := by decide +kernel
private theorem lpOrbitChunk226_1_1 : ∀ q ∈ lpWires226_1_1, orbitChoiceValid tenOrbitShape226 lpAssume226_1 28 q := by decide +kernel
theorem lpOrbitOk226_1 : ∀ q ∈ lpWires226_1, orbitChoiceValid tenOrbitShape226 lpAssume226_1 28 q := by
  intro q h
  simp only [lpWires226_1,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk226_1_0 _ h
  · exact lpOrbitChunk226_1_1 _ h

end UnionClosedBoundary.FiniteMask
