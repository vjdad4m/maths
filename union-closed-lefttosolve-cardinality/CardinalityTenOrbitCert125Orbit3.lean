import CardinalityTenOrbitCert125Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk125_3_0 : ∀ q ∈ lpWires125_3_0, orbitChoiceValid tenOrbitShape125 lpAssume125_3 793 q := by decide +kernel
private theorem lpOrbitChunk125_3_1 : ∀ q ∈ lpWires125_3_1, orbitChoiceValid tenOrbitShape125 lpAssume125_3 793 q := by decide +kernel
private theorem lpOrbitChunk125_3_2 : ∀ q ∈ lpWires125_3_2, orbitChoiceValid tenOrbitShape125 lpAssume125_3 793 q := by decide +kernel
theorem lpOrbitOk125_3 : ∀ q ∈ lpWires125_3, orbitChoiceValid tenOrbitShape125 lpAssume125_3 793 q := by
  intro q h
  simp only [lpWires125_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk125_3_0 _ h
  · exact lpOrbitChunk125_3_1 _ h
  · exact lpOrbitChunk125_3_2 _ h

end UnionClosedBoundary.FiniteMask
