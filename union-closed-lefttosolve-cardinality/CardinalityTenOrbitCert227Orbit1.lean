import CardinalityTenOrbitCert227Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk227_1_0 : ∀ q ∈ lpWires227_1_0, orbitChoiceValid tenOrbitShape227 lpAssume227_1 28 q := by decide +kernel
private theorem lpOrbitChunk227_1_1 : ∀ q ∈ lpWires227_1_1, orbitChoiceValid tenOrbitShape227 lpAssume227_1 28 q := by decide +kernel
theorem lpOrbitOk227_1 : ∀ q ∈ lpWires227_1, orbitChoiceValid tenOrbitShape227 lpAssume227_1 28 q := by
  intro q h
  simp only [lpWires227_1,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk227_1_0 _ h
  · exact lpOrbitChunk227_1_1 _ h

end UnionClosedBoundary.FiniteMask
