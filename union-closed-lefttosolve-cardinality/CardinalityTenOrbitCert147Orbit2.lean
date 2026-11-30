import CardinalityTenOrbitCert147Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk147_2_0 : ∀ q ∈ lpWires147_2_0, orbitChoiceValid tenOrbitShape147 lpAssume147_2 49 q := by decide +kernel
private theorem lpOrbitChunk147_2_1 : ∀ q ∈ lpWires147_2_1, orbitChoiceValid tenOrbitShape147 lpAssume147_2 49 q := by decide +kernel
private theorem lpOrbitChunk147_2_2 : ∀ q ∈ lpWires147_2_2, orbitChoiceValid tenOrbitShape147 lpAssume147_2 49 q := by decide +kernel
private theorem lpOrbitChunk147_2_3 : ∀ q ∈ lpWires147_2_3, orbitChoiceValid tenOrbitShape147 lpAssume147_2 49 q := by decide +kernel
theorem lpOrbitOk147_2 : ∀ q ∈ lpWires147_2, orbitChoiceValid tenOrbitShape147 lpAssume147_2 49 q := by
  intro q h
  simp only [lpWires147_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h
  · exact lpOrbitChunk147_2_0 _ h
  · exact lpOrbitChunk147_2_1 _ h
  · exact lpOrbitChunk147_2_2 _ h
  · exact lpOrbitChunk147_2_3 _ h

end UnionClosedBoundary.FiniteMask
