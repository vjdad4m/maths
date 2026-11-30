import CardinalityTenOrbitCert31Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk31_2_0 : ∀ q ∈ lpWires31_2_0, orbitChoiceValid tenOrbitShape31 lpAssume31_2 289 q := by decide +kernel
private theorem lpOrbitChunk31_2_1 : ∀ q ∈ lpWires31_2_1, orbitChoiceValid tenOrbitShape31 lpAssume31_2 289 q := by decide +kernel
theorem lpOrbitOk31_2 : ∀ q ∈ lpWires31_2, orbitChoiceValid tenOrbitShape31 lpAssume31_2 289 q := by
  intro q h
  simp only [lpWires31_2,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk31_2_0 _ h
  · exact lpOrbitChunk31_2_1 _ h

end UnionClosedBoundary.FiniteMask
