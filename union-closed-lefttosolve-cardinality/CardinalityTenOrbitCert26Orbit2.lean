import CardinalityTenOrbitCert26Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk26_2_0 : ∀ q ∈ lpWires26_2_0, orbitChoiceValid tenOrbitShape26 lpAssume26_2 387 q := by decide +kernel
private theorem lpOrbitChunk26_2_1 : ∀ q ∈ lpWires26_2_1, orbitChoiceValid tenOrbitShape26 lpAssume26_2 387 q := by decide +kernel
private theorem lpOrbitChunk26_2_2 : ∀ q ∈ lpWires26_2_2, orbitChoiceValid tenOrbitShape26 lpAssume26_2 387 q := by decide +kernel
theorem lpOrbitOk26_2 : ∀ q ∈ lpWires26_2, orbitChoiceValid tenOrbitShape26 lpAssume26_2 387 q := by
  intro q h
  simp only [lpWires26_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk26_2_0 _ h
  · exact lpOrbitChunk26_2_1 _ h
  · exact lpOrbitChunk26_2_2 _ h

end UnionClosedBoundary.FiniteMask
