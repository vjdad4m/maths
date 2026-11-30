import CardinalityTenOrbitCert66Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk66_2_0 : ∀ q ∈ lpWires66_2_0, orbitChoiceValid tenOrbitShape66 lpAssume66_2 51 q := by decide +kernel
private theorem lpOrbitChunk66_2_1 : ∀ q ∈ lpWires66_2_1, orbitChoiceValid tenOrbitShape66 lpAssume66_2 51 q := by decide +kernel
private theorem lpOrbitChunk66_2_2 : ∀ q ∈ lpWires66_2_2, orbitChoiceValid tenOrbitShape66 lpAssume66_2 51 q := by decide +kernel
theorem lpOrbitOk66_2 : ∀ q ∈ lpWires66_2, orbitChoiceValid tenOrbitShape66 lpAssume66_2 51 q := by
  intro q h
  simp only [lpWires66_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk66_2_0 _ h
  · exact lpOrbitChunk66_2_1 _ h
  · exact lpOrbitChunk66_2_2 _ h

end UnionClosedBoundary.FiniteMask
