import CardinalityTenOrbitCert179Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk179_1_0 : ∀ q ∈ lpWires179_1_0, orbitChoiceValid tenOrbitShape179 lpAssume179_1 112 q := by decide +kernel
private theorem lpOrbitChunk179_1_1 : ∀ q ∈ lpWires179_1_1, orbitChoiceValid tenOrbitShape179 lpAssume179_1 112 q := by decide +kernel
private theorem lpOrbitChunk179_1_2 : ∀ q ∈ lpWires179_1_2, orbitChoiceValid tenOrbitShape179 lpAssume179_1 112 q := by decide +kernel
theorem lpOrbitOk179_1 : ∀ q ∈ lpWires179_1, orbitChoiceValid tenOrbitShape179 lpAssume179_1 112 q := by
  intro q h
  simp only [lpWires179_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk179_1_0 _ h
  · exact lpOrbitChunk179_1_1 _ h
  · exact lpOrbitChunk179_1_2 _ h

end UnionClosedBoundary.FiniteMask
