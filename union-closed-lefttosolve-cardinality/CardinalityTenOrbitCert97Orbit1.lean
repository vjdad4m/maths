import CardinalityTenOrbitCert97Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk97_1_0 : ∀ q ∈ lpWires97_1_0, orbitChoiceValid tenOrbitShape97 lpAssume97_1 97 q := by decide +kernel
private theorem lpOrbitChunk97_1_1 : ∀ q ∈ lpWires97_1_1, orbitChoiceValid tenOrbitShape97 lpAssume97_1 97 q := by decide +kernel
private theorem lpOrbitChunk97_1_2 : ∀ q ∈ lpWires97_1_2, orbitChoiceValid tenOrbitShape97 lpAssume97_1 97 q := by decide +kernel
theorem lpOrbitOk97_1 : ∀ q ∈ lpWires97_1, orbitChoiceValid tenOrbitShape97 lpAssume97_1 97 q := by
  intro q h
  simp only [lpWires97_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk97_1_0 _ h
  · exact lpOrbitChunk97_1_1 _ h
  · exact lpOrbitChunk97_1_2 _ h

end UnionClosedBoundary.FiniteMask
