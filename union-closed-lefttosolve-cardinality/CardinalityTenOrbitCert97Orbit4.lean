import CardinalityTenOrbitCert97Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk97_4_0 : ∀ q ∈ lpWires97_4_0, orbitChoiceValid tenOrbitShape97 lpAssume97_4 224 q := by decide +kernel
private theorem lpOrbitChunk97_4_1 : ∀ q ∈ lpWires97_4_1, orbitChoiceValid tenOrbitShape97 lpAssume97_4 224 q := by decide +kernel
theorem lpOrbitOk97_4 : ∀ q ∈ lpWires97_4, orbitChoiceValid tenOrbitShape97 lpAssume97_4 224 q := by
  intro q h
  simp only [lpWires97_4,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk97_4_0 _ h
  · exact lpOrbitChunk97_4_1 _ h

end UnionClosedBoundary.FiniteMask
