import CardinalityTenOrbitCert26Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk26_1_0 : ∀ q ∈ lpWires26_1_0, orbitChoiceValid tenOrbitShape26 lpAssume26_1 131 q := by decide +kernel
private theorem lpOrbitChunk26_1_1 : ∀ q ∈ lpWires26_1_1, orbitChoiceValid tenOrbitShape26 lpAssume26_1 131 q := by decide +kernel
private theorem lpOrbitChunk26_1_2 : ∀ q ∈ lpWires26_1_2, orbitChoiceValid tenOrbitShape26 lpAssume26_1 131 q := by decide +kernel
theorem lpOrbitOk26_1 : ∀ q ∈ lpWires26_1, orbitChoiceValid tenOrbitShape26 lpAssume26_1 131 q := by
  intro q h
  simp only [lpWires26_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk26_1_0 _ h
  · exact lpOrbitChunk26_1_1 _ h
  · exact lpOrbitChunk26_1_2 _ h

end UnionClosedBoundary.FiniteMask
