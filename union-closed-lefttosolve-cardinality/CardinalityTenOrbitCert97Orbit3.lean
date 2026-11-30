import CardinalityTenOrbitCert97Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk97_3_0 : ∀ q ∈ lpWires97_3_0, orbitChoiceValid tenOrbitShape97 lpAssume97_3 109 q := by decide +kernel
private theorem lpOrbitChunk97_3_1 : ∀ q ∈ lpWires97_3_1, orbitChoiceValid tenOrbitShape97 lpAssume97_3 109 q := by decide +kernel
private theorem lpOrbitChunk97_3_2 : ∀ q ∈ lpWires97_3_2, orbitChoiceValid tenOrbitShape97 lpAssume97_3 109 q := by decide +kernel
theorem lpOrbitOk97_3 : ∀ q ∈ lpWires97_3, orbitChoiceValid tenOrbitShape97 lpAssume97_3 109 q := by
  intro q h
  simp only [lpWires97_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk97_3_0 _ h
  · exact lpOrbitChunk97_3_1 _ h
  · exact lpOrbitChunk97_3_2 _ h

end UnionClosedBoundary.FiniteMask
