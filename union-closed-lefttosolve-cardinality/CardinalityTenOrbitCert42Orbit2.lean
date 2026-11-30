import CardinalityTenOrbitCert42Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk42_2_0 : ∀ q ∈ lpWires42_2_0, orbitChoiceValid tenOrbitShape42 lpAssume42_2 193 q := by decide +kernel
private theorem lpOrbitChunk42_2_1 : ∀ q ∈ lpWires42_2_1, orbitChoiceValid tenOrbitShape42 lpAssume42_2 193 q := by decide +kernel
private theorem lpOrbitChunk42_2_2 : ∀ q ∈ lpWires42_2_2, orbitChoiceValid tenOrbitShape42 lpAssume42_2 193 q := by decide +kernel
theorem lpOrbitOk42_2 : ∀ q ∈ lpWires42_2, orbitChoiceValid tenOrbitShape42 lpAssume42_2 193 q := by
  intro q h
  simp only [lpWires42_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk42_2_0 _ h
  · exact lpOrbitChunk42_2_1 _ h
  · exact lpOrbitChunk42_2_2 _ h

end UnionClosedBoundary.FiniteMask
