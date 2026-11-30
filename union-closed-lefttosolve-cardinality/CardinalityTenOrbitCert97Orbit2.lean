import CardinalityTenOrbitCert97Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk97_2_0 : ∀ q ∈ lpWires97_2_0, orbitChoiceValid tenOrbitShape97 lpAssume97_2 225 q := by decide +kernel
private theorem lpOrbitChunk97_2_1 : ∀ q ∈ lpWires97_2_1, orbitChoiceValid tenOrbitShape97 lpAssume97_2 225 q := by decide +kernel
private theorem lpOrbitChunk97_2_2 : ∀ q ∈ lpWires97_2_2, orbitChoiceValid tenOrbitShape97 lpAssume97_2 225 q := by decide +kernel
theorem lpOrbitOk97_2 : ∀ q ∈ lpWires97_2, orbitChoiceValid tenOrbitShape97 lpAssume97_2 225 q := by
  intro q h
  simp only [lpWires97_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk97_2_0 _ h
  · exact lpOrbitChunk97_2_1 _ h
  · exact lpOrbitChunk97_2_2 _ h

end UnionClosedBoundary.FiniteMask
