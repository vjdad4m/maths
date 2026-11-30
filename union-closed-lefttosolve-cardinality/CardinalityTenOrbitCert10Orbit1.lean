import CardinalityTenOrbitCert10Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk10_1_0 : ∀ q ∈ lpWires10_1_0, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by decide +kernel
private theorem lpOrbitChunk10_1_1 : ∀ q ∈ lpWires10_1_1, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by decide +kernel
private theorem lpOrbitChunk10_1_2 : ∀ q ∈ lpWires10_1_2, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by decide +kernel
private theorem lpOrbitChunk10_1_3 : ∀ q ∈ lpWires10_1_3, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by decide +kernel
private theorem lpOrbitChunk10_1_4 : ∀ q ∈ lpWires10_1_4, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by decide +kernel
theorem lpOrbitOk10_1 : ∀ q ∈ lpWires10_1, orbitChoiceValid tenOrbitShape10 lpAssume10_1 263 q := by
  intro q h
  simp only [lpWires10_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk10_1_0 _ h
  · exact lpOrbitChunk10_1_1 _ h
  · exact lpOrbitChunk10_1_2 _ h
  · exact lpOrbitChunk10_1_3 _ h
  · exact lpOrbitChunk10_1_4 _ h

end UnionClosedBoundary.FiniteMask
