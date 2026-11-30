import CardinalityTenOrbitCert16Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk16_1_0 : ∀ q ∈ lpWires16_1_0, orbitChoiceValid tenOrbitShape16 lpAssume16_1 67 q := by decide +kernel
private theorem lpOrbitChunk16_1_1 : ∀ q ∈ lpWires16_1_1, orbitChoiceValid tenOrbitShape16 lpAssume16_1 67 q := by decide +kernel
private theorem lpOrbitChunk16_1_2 : ∀ q ∈ lpWires16_1_2, orbitChoiceValid tenOrbitShape16 lpAssume16_1 67 q := by decide +kernel
theorem lpOrbitOk16_1 : ∀ q ∈ lpWires16_1, orbitChoiceValid tenOrbitShape16 lpAssume16_1 67 q := by
  intro q h
  simp only [lpWires16_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk16_1_0 _ h
  · exact lpOrbitChunk16_1_1 _ h
  · exact lpOrbitChunk16_1_2 _ h

end UnionClosedBoundary.FiniteMask
