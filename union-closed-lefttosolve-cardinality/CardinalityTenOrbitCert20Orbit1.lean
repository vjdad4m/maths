import CardinalityTenOrbitCert20Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk20_1_0 : ∀ q ∈ lpWires20_1_0, orbitChoiceValid tenOrbitShape20 lpAssume20_1 131 q := by decide +kernel
private theorem lpOrbitChunk20_1_1 : ∀ q ∈ lpWires20_1_1, orbitChoiceValid tenOrbitShape20 lpAssume20_1 131 q := by decide +kernel
private theorem lpOrbitChunk20_1_2 : ∀ q ∈ lpWires20_1_2, orbitChoiceValid tenOrbitShape20 lpAssume20_1 131 q := by decide +kernel
private theorem lpOrbitChunk20_1_3 : ∀ q ∈ lpWires20_1_3, orbitChoiceValid tenOrbitShape20 lpAssume20_1 131 q := by decide +kernel
theorem lpOrbitOk20_1 : ∀ q ∈ lpWires20_1, orbitChoiceValid tenOrbitShape20 lpAssume20_1 131 q := by
  intro q h
  simp only [lpWires20_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h
  · exact lpOrbitChunk20_1_0 _ h
  · exact lpOrbitChunk20_1_1 _ h
  · exact lpOrbitChunk20_1_2 _ h
  · exact lpOrbitChunk20_1_3 _ h

end UnionClosedBoundary.FiniteMask
