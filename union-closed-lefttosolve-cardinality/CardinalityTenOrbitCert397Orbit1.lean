import CardinalityTenOrbitCert397Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk397_1_0 : ∀ q ∈ lpWires397_1_0, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by decide +kernel
private theorem lpOrbitChunk397_1_1 : ∀ q ∈ lpWires397_1_1, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by decide +kernel
private theorem lpOrbitChunk397_1_2 : ∀ q ∈ lpWires397_1_2, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by decide +kernel
private theorem lpOrbitChunk397_1_3 : ∀ q ∈ lpWires397_1_3, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by decide +kernel
private theorem lpOrbitChunk397_1_4 : ∀ q ∈ lpWires397_1_4, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by decide +kernel
theorem lpOrbitOk397_1 : ∀ q ∈ lpWires397_1, orbitChoiceValid tenOrbitShape397 lpAssume397_1 198 q := by
  intro q h
  simp only [lpWires397_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk397_1_0 _ h
  · exact lpOrbitChunk397_1_1 _ h
  · exact lpOrbitChunk397_1_2 _ h
  · exact lpOrbitChunk397_1_3 _ h
  · exact lpOrbitChunk397_1_4 _ h

end UnionClosedBoundary.FiniteMask
