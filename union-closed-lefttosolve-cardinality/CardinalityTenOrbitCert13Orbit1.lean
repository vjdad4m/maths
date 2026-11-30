import CardinalityTenOrbitCert13Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk13_1_0 : ∀ q ∈ lpWires13_1_0, orbitChoiceValid tenOrbitShape13 lpAssume13_1 259 q := by decide +kernel
private theorem lpOrbitChunk13_1_1 : ∀ q ∈ lpWires13_1_1, orbitChoiceValid tenOrbitShape13 lpAssume13_1 259 q := by decide +kernel
private theorem lpOrbitChunk13_1_2 : ∀ q ∈ lpWires13_1_2, orbitChoiceValid tenOrbitShape13 lpAssume13_1 259 q := by decide +kernel
theorem lpOrbitOk13_1 : ∀ q ∈ lpWires13_1, orbitChoiceValid tenOrbitShape13 lpAssume13_1 259 q := by
  intro q h
  simp only [lpWires13_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk13_1_0 _ h
  · exact lpOrbitChunk13_1_1 _ h
  · exact lpOrbitChunk13_1_2 _ h

end UnionClosedBoundary.FiniteMask
