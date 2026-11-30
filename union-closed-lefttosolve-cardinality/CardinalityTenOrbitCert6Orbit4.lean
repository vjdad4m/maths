import CardinalityTenOrbitCert6Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk6_4_0 : ∀ q ∈ lpWires6_4_0, orbitChoiceValid tenOrbitShape6 lpAssume6_4 775 q := by decide +kernel
private theorem lpOrbitChunk6_4_1 : ∀ q ∈ lpWires6_4_1, orbitChoiceValid tenOrbitShape6 lpAssume6_4 775 q := by decide +kernel
private theorem lpOrbitChunk6_4_2 : ∀ q ∈ lpWires6_4_2, orbitChoiceValid tenOrbitShape6 lpAssume6_4 775 q := by decide +kernel
theorem lpOrbitOk6_4 : ∀ q ∈ lpWires6_4, orbitChoiceValid tenOrbitShape6 lpAssume6_4 775 q := by
  intro q h
  simp only [lpWires6_4,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk6_4_0 _ h
  · exact lpOrbitChunk6_4_1 _ h
  · exact lpOrbitChunk6_4_2 _ h

end UnionClosedBoundary.FiniteMask
