import CardinalityTenOrbitCert179Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk179_2_0 : ∀ q ∈ lpWires179_2_0, orbitChoiceValid tenOrbitShape179 lpAssume179_2 113 q := by decide +kernel
private theorem lpOrbitChunk179_2_1 : ∀ q ∈ lpWires179_2_1, orbitChoiceValid tenOrbitShape179 lpAssume179_2 113 q := by decide +kernel
private theorem lpOrbitChunk179_2_2 : ∀ q ∈ lpWires179_2_2, orbitChoiceValid tenOrbitShape179 lpAssume179_2 113 q := by decide +kernel
theorem lpOrbitOk179_2 : ∀ q ∈ lpWires179_2, orbitChoiceValid tenOrbitShape179 lpAssume179_2 113 q := by
  intro q h
  simp only [lpWires179_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk179_2_0 _ h
  · exact lpOrbitChunk179_2_1 _ h
  · exact lpOrbitChunk179_2_2 _ h

end UnionClosedBoundary.FiniteMask
