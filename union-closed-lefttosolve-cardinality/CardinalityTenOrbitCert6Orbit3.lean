import CardinalityTenOrbitCert6Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk6_3_0 : ∀ q ∈ lpWires6_3_0, orbitChoiceValid tenOrbitShape6 lpAssume6_3 135 q := by decide +kernel
private theorem lpOrbitChunk6_3_1 : ∀ q ∈ lpWires6_3_1, orbitChoiceValid tenOrbitShape6 lpAssume6_3 135 q := by decide +kernel
private theorem lpOrbitChunk6_3_2 : ∀ q ∈ lpWires6_3_2, orbitChoiceValid tenOrbitShape6 lpAssume6_3 135 q := by decide +kernel
theorem lpOrbitOk6_3 : ∀ q ∈ lpWires6_3, orbitChoiceValid tenOrbitShape6 lpAssume6_3 135 q := by
  intro q h
  simp only [lpWires6_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk6_3_0 _ h
  · exact lpOrbitChunk6_3_1 _ h
  · exact lpOrbitChunk6_3_2 _ h

end UnionClosedBoundary.FiniteMask
