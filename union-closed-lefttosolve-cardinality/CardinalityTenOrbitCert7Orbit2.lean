import CardinalityTenOrbitCert7Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk7_2_0 : ∀ q ∈ lpWires7_2_0, orbitChoiceValid tenOrbitShape7 lpAssume7_2 135 q := by decide +kernel
private theorem lpOrbitChunk7_2_1 : ∀ q ∈ lpWires7_2_1, orbitChoiceValid tenOrbitShape7 lpAssume7_2 135 q := by decide +kernel
private theorem lpOrbitChunk7_2_2 : ∀ q ∈ lpWires7_2_2, orbitChoiceValid tenOrbitShape7 lpAssume7_2 135 q := by decide +kernel
theorem lpOrbitOk7_2 : ∀ q ∈ lpWires7_2, orbitChoiceValid tenOrbitShape7 lpAssume7_2 135 q := by
  intro q h
  simp only [lpWires7_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk7_2_0 _ h
  · exact lpOrbitChunk7_2_1 _ h
  · exact lpOrbitChunk7_2_2 _ h

end UnionClosedBoundary.FiniteMask
