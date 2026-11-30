import CardinalityTenOrbitCert125Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk125_4_0 : ∀ q ∈ lpWires125_4_0, orbitChoiceValid tenOrbitShape125 lpAssume125_4 56 q := by decide +kernel
private theorem lpOrbitChunk125_4_1 : ∀ q ∈ lpWires125_4_1, orbitChoiceValid tenOrbitShape125 lpAssume125_4 56 q := by decide +kernel
theorem lpOrbitOk125_4 : ∀ q ∈ lpWires125_4, orbitChoiceValid tenOrbitShape125 lpAssume125_4 56 q := by
  intro q h
  simp only [lpWires125_4,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk125_4_0 _ h
  · exact lpOrbitChunk125_4_1 _ h

end UnionClosedBoundary.FiniteMask
