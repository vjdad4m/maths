import CardinalityTenOrbitCert397Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk397_2_0 : ∀ q ∈ lpWires397_2_0, orbitChoiceValid tenOrbitShape397 lpAssume397_2 194 q := by decide +kernel
private theorem lpOrbitChunk397_2_1 : ∀ q ∈ lpWires397_2_1, orbitChoiceValid tenOrbitShape397 lpAssume397_2 194 q := by decide +kernel
private theorem lpOrbitChunk397_2_2 : ∀ q ∈ lpWires397_2_2, orbitChoiceValid tenOrbitShape397 lpAssume397_2 194 q := by decide +kernel
theorem lpOrbitOk397_2 : ∀ q ∈ lpWires397_2, orbitChoiceValid tenOrbitShape397 lpAssume397_2 194 q := by
  intro q h
  simp only [lpWires397_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk397_2_0 _ h
  · exact lpOrbitChunk397_2_1 _ h
  · exact lpOrbitChunk397_2_2 _ h

end UnionClosedBoundary.FiniteMask
