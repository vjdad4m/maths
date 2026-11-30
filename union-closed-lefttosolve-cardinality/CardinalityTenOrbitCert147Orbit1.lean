import CardinalityTenOrbitCert147Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk147_1_0 : ∀ q ∈ lpWires147_1_0, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by decide +kernel
private theorem lpOrbitChunk147_1_1 : ∀ q ∈ lpWires147_1_1, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by decide +kernel
private theorem lpOrbitChunk147_1_2 : ∀ q ∈ lpWires147_1_2, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by decide +kernel
private theorem lpOrbitChunk147_1_3 : ∀ q ∈ lpWires147_1_3, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by decide +kernel
private theorem lpOrbitChunk147_1_4 : ∀ q ∈ lpWires147_1_4, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by decide +kernel
theorem lpOrbitOk147_1 : ∀ q ∈ lpWires147_1, orbitChoiceValid tenOrbitShape147 lpAssume147_1 113 q := by
  intro q h
  simp only [lpWires147_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk147_1_0 _ h
  · exact lpOrbitChunk147_1_1 _ h
  · exact lpOrbitChunk147_1_2 _ h
  · exact lpOrbitChunk147_1_3 _ h
  · exact lpOrbitChunk147_1_4 _ h

end UnionClosedBoundary.FiniteMask
