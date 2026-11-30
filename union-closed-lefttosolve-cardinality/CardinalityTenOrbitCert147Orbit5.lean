import CardinalityTenOrbitCert147Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk147_5_0 : ∀ q ∈ lpWires147_5_0, orbitChoiceValid tenOrbitShape147 lpAssume147_5 400 q := by decide +kernel
private theorem lpOrbitChunk147_5_1 : ∀ q ∈ lpWires147_5_1, orbitChoiceValid tenOrbitShape147 lpAssume147_5 400 q := by decide +kernel
theorem lpOrbitOk147_5 : ∀ q ∈ lpWires147_5, orbitChoiceValid tenOrbitShape147 lpAssume147_5 400 q := by
  intro q h
  simp only [lpWires147_5,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk147_5_0 _ h
  · exact lpOrbitChunk147_5_1 _ h

end UnionClosedBoundary.FiniteMask
