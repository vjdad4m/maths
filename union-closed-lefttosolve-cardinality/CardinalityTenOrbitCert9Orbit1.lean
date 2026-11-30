import CardinalityTenOrbitCert9Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk9_1_0 : ∀ q ∈ lpWires9_1_0, orbitChoiceValid tenOrbitShape9 lpAssume9_1 7 q := by decide +kernel
private theorem lpOrbitChunk9_1_1 : ∀ q ∈ lpWires9_1_1, orbitChoiceValid tenOrbitShape9 lpAssume9_1 7 q := by decide +kernel
private theorem lpOrbitChunk9_1_2 : ∀ q ∈ lpWires9_1_2, orbitChoiceValid tenOrbitShape9 lpAssume9_1 7 q := by decide +kernel
theorem lpOrbitOk9_1 : ∀ q ∈ lpWires9_1, orbitChoiceValid tenOrbitShape9 lpAssume9_1 7 q := by
  intro q h
  simp only [lpWires9_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk9_1_0 _ h
  · exact lpOrbitChunk9_1_1 _ h
  · exact lpOrbitChunk9_1_2 _ h

end UnionClosedBoundary.FiniteMask
