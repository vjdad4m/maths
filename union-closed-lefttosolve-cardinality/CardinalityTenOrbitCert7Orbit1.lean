import CardinalityTenOrbitCert7Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk7_1_0 : ∀ q ∈ lpWires7_1_0, orbitChoiceValid tenOrbitShape7 lpAssume7_1 7 q := by decide +kernel
private theorem lpOrbitChunk7_1_1 : ∀ q ∈ lpWires7_1_1, orbitChoiceValid tenOrbitShape7 lpAssume7_1 7 q := by decide +kernel
private theorem lpOrbitChunk7_1_2 : ∀ q ∈ lpWires7_1_2, orbitChoiceValid tenOrbitShape7 lpAssume7_1 7 q := by decide +kernel
theorem lpOrbitOk7_1 : ∀ q ∈ lpWires7_1, orbitChoiceValid tenOrbitShape7 lpAssume7_1 7 q := by
  intro q h
  simp only [lpWires7_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk7_1_0 _ h
  · exact lpOrbitChunk7_1_1 _ h
  · exact lpOrbitChunk7_1_2 _ h

end UnionClosedBoundary.FiniteMask
