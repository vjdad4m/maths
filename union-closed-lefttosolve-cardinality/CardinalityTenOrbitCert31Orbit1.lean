import CardinalityTenOrbitCert31Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk31_1_0 : ∀ q ∈ lpWires31_1_0, orbitChoiceValid tenOrbitShape31 lpAssume31_1 291 q := by decide +kernel
private theorem lpOrbitChunk31_1_1 : ∀ q ∈ lpWires31_1_1, orbitChoiceValid tenOrbitShape31 lpAssume31_1 291 q := by decide +kernel
private theorem lpOrbitChunk31_1_2 : ∀ q ∈ lpWires31_1_2, orbitChoiceValid tenOrbitShape31 lpAssume31_1 291 q := by decide +kernel
theorem lpOrbitOk31_1 : ∀ q ∈ lpWires31_1, orbitChoiceValid tenOrbitShape31 lpAssume31_1 291 q := by
  intro q h
  simp only [lpWires31_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk31_1_0 _ h
  · exact lpOrbitChunk31_1_1 _ h
  · exact lpOrbitChunk31_1_2 _ h

end UnionClosedBoundary.FiniteMask
