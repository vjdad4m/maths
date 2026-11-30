import CardinalityTenOrbitCert6Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk6_2_0 : ∀ q ∈ lpWires6_2_0, orbitChoiceValid tenOrbitShape6 lpAssume6_2 519 q := by decide +kernel
private theorem lpOrbitChunk6_2_1 : ∀ q ∈ lpWires6_2_1, orbitChoiceValid tenOrbitShape6 lpAssume6_2 519 q := by decide +kernel
private theorem lpOrbitChunk6_2_2 : ∀ q ∈ lpWires6_2_2, orbitChoiceValid tenOrbitShape6 lpAssume6_2 519 q := by decide +kernel
theorem lpOrbitOk6_2 : ∀ q ∈ lpWires6_2, orbitChoiceValid tenOrbitShape6 lpAssume6_2 519 q := by
  intro q h
  simp only [lpWires6_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk6_2_0 _ h
  · exact lpOrbitChunk6_2_1 _ h
  · exact lpOrbitChunk6_2_2 _ h

end UnionClosedBoundary.FiniteMask
