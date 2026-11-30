import CardinalityTenOrbitCert179Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk179_3_0 : ∀ q ∈ lpWires179_3_0, orbitChoiceValid tenOrbitShape179 lpAssume179_3 49 q := by decide +kernel
private theorem lpOrbitChunk179_3_1 : ∀ q ∈ lpWires179_3_1, orbitChoiceValid tenOrbitShape179 lpAssume179_3 49 q := by decide +kernel
theorem lpOrbitOk179_3 : ∀ q ∈ lpWires179_3, orbitChoiceValid tenOrbitShape179 lpAssume179_3 49 q := by
  intro q h
  simp only [lpWires179_3,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk179_3_0 _ h
  · exact lpOrbitChunk179_3_1 _ h

end UnionClosedBoundary.FiniteMask
