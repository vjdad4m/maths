import CardinalityTenOrbitCert202Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk202_2_0 : ∀ q ∈ lpWires202_2_0, orbitChoiceValid tenOrbitShape202 lpAssume202_2 101 q := by decide +kernel
private theorem lpOrbitChunk202_2_1 : ∀ q ∈ lpWires202_2_1, orbitChoiceValid tenOrbitShape202 lpAssume202_2 101 q := by decide +kernel
private theorem lpOrbitChunk202_2_2 : ∀ q ∈ lpWires202_2_2, orbitChoiceValid tenOrbitShape202 lpAssume202_2 101 q := by decide +kernel
theorem lpOrbitOk202_2 : ∀ q ∈ lpWires202_2, orbitChoiceValid tenOrbitShape202 lpAssume202_2 101 q := by
  intro q h
  simp only [lpWires202_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk202_2_0 _ h
  · exact lpOrbitChunk202_2_1 _ h
  · exact lpOrbitChunk202_2_2 _ h

end UnionClosedBoundary.FiniteMask
