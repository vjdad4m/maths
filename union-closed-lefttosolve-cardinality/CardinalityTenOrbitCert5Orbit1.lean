import CardinalityTenOrbitCert5Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk5_1_0 : ∀ q ∈ lpWires5_1_0, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by decide +kernel
private theorem lpOrbitChunk5_1_1 : ∀ q ∈ lpWires5_1_1, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by decide +kernel
private theorem lpOrbitChunk5_1_2 : ∀ q ∈ lpWires5_1_2, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by decide +kernel
private theorem lpOrbitChunk5_1_3 : ∀ q ∈ lpWires5_1_3, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by decide +kernel
private theorem lpOrbitChunk5_1_4 : ∀ q ∈ lpWires5_1_4, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by decide +kernel
theorem lpOrbitOk5_1 : ∀ q ∈ lpWires5_1, orbitChoiceValid tenOrbitShape5 lpAssume5_1 7 q := by
  intro q h
  simp only [lpWires5_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk5_1_0 _ h
  · exact lpOrbitChunk5_1_1 _ h
  · exact lpOrbitChunk5_1_2 _ h
  · exact lpOrbitChunk5_1_3 _ h
  · exact lpOrbitChunk5_1_4 _ h

end UnionClosedBoundary.FiniteMask
