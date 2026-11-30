import CardinalityTenOrbitCert202Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk202_1_0 : ∀ q ∈ lpWires202_1_0, orbitChoiceValid tenOrbitShape202 lpAssume202_1 100 q := by decide +kernel
private theorem lpOrbitChunk202_1_1 : ∀ q ∈ lpWires202_1_1, orbitChoiceValid tenOrbitShape202 lpAssume202_1 100 q := by decide +kernel
private theorem lpOrbitChunk202_1_2 : ∀ q ∈ lpWires202_1_2, orbitChoiceValid tenOrbitShape202 lpAssume202_1 100 q := by decide +kernel
theorem lpOrbitOk202_1 : ∀ q ∈ lpWires202_1, orbitChoiceValid tenOrbitShape202 lpAssume202_1 100 q := by
  intro q h
  simp only [lpWires202_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk202_1_0 _ h
  · exact lpOrbitChunk202_1_1 _ h
  · exact lpOrbitChunk202_1_2 _ h

end UnionClosedBoundary.FiniteMask
