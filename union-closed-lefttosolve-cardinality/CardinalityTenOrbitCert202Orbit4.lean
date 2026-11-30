import CardinalityTenOrbitCert202Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk202_4_0 : ∀ q ∈ lpWires202_4_0, orbitChoiceValid tenOrbitShape202 lpAssume202_4 224 q := by decide +kernel
private theorem lpOrbitChunk202_4_1 : ∀ q ∈ lpWires202_4_1, orbitChoiceValid tenOrbitShape202 lpAssume202_4 224 q := by decide +kernel
theorem lpOrbitOk202_4 : ∀ q ∈ lpWires202_4, orbitChoiceValid tenOrbitShape202 lpAssume202_4 224 q := by
  intro q h
  simp only [lpWires202_4,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk202_4_0 _ h
  · exact lpOrbitChunk202_4_1 _ h

end UnionClosedBoundary.FiniteMask
