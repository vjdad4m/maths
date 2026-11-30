import CardinalityTenOrbitCert190Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk190_1_0 : ∀ q ∈ lpWires190_1_0, orbitChoiceValid tenOrbitShape190 lpAssume190_1 97 q := by decide +kernel
private theorem lpOrbitChunk190_1_1 : ∀ q ∈ lpWires190_1_1, orbitChoiceValid tenOrbitShape190 lpAssume190_1 97 q := by decide +kernel
theorem lpOrbitOk190_1 : ∀ q ∈ lpWires190_1, orbitChoiceValid tenOrbitShape190 lpAssume190_1 97 q := by
  intro q h
  simp only [lpWires190_1,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk190_1_0 _ h
  · exact lpOrbitChunk190_1_1 _ h

end UnionClosedBoundary.FiniteMask
