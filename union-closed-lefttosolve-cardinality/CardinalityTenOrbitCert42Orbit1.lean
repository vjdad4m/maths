import CardinalityTenOrbitCert42Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk42_1_0 : ∀ q ∈ lpWires42_1_0, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by decide +kernel
private theorem lpOrbitChunk42_1_1 : ∀ q ∈ lpWires42_1_1, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by decide +kernel
private theorem lpOrbitChunk42_1_2 : ∀ q ∈ lpWires42_1_2, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by decide +kernel
private theorem lpOrbitChunk42_1_3 : ∀ q ∈ lpWires42_1_3, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by decide +kernel
private theorem lpOrbitChunk42_1_4 : ∀ q ∈ lpWires42_1_4, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by decide +kernel
theorem lpOrbitOk42_1 : ∀ q ∈ lpWires42_1, orbitChoiceValid tenOrbitShape42 lpAssume42_1 195 q := by
  intro q h
  simp only [lpWires42_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk42_1_0 _ h
  · exact lpOrbitChunk42_1_1 _ h
  · exact lpOrbitChunk42_1_2 _ h
  · exact lpOrbitChunk42_1_3 _ h
  · exact lpOrbitChunk42_1_4 _ h

end UnionClosedBoundary.FiniteMask
