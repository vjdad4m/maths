import CardinalityTenOrbitCert59Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk59_2_0 : ∀ q ∈ lpWires59_2_0, orbitChoiceValid tenOrbitShape59 lpAssume59_2 147 q := by decide +kernel
private theorem lpOrbitChunk59_2_1 : ∀ q ∈ lpWires59_2_1, orbitChoiceValid tenOrbitShape59 lpAssume59_2 147 q := by decide +kernel
private theorem lpOrbitChunk59_2_2 : ∀ q ∈ lpWires59_2_2, orbitChoiceValid tenOrbitShape59 lpAssume59_2 147 q := by decide +kernel
theorem lpOrbitOk59_2 : ∀ q ∈ lpWires59_2, orbitChoiceValid tenOrbitShape59 lpAssume59_2 147 q := by
  intro q h
  simp only [lpWires59_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk59_2_0 _ h
  · exact lpOrbitChunk59_2_1 _ h
  · exact lpOrbitChunk59_2_2 _ h

end UnionClosedBoundary.FiniteMask
