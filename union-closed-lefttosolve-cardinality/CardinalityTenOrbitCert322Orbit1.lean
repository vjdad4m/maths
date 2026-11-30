import CardinalityTenOrbitCert322Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk322_1_0 : ∀ q ∈ lpWires322_1_0, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by decide +kernel
private theorem lpOrbitChunk322_1_1 : ∀ q ∈ lpWires322_1_1, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by decide +kernel
private theorem lpOrbitChunk322_1_2 : ∀ q ∈ lpWires322_1_2, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by decide +kernel
private theorem lpOrbitChunk322_1_3 : ∀ q ∈ lpWires322_1_3, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by decide +kernel
private theorem lpOrbitChunk322_1_4 : ∀ q ∈ lpWires322_1_4, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by decide +kernel
theorem lpOrbitOk322_1 : ∀ q ∈ lpWires322_1, orbitChoiceValid tenOrbitShape322 lpAssume322_1 56 q := by
  intro q h
  simp only [lpWires322_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk322_1_0 _ h
  · exact lpOrbitChunk322_1_1 _ h
  · exact lpOrbitChunk322_1_2 _ h
  · exact lpOrbitChunk322_1_3 _ h
  · exact lpOrbitChunk322_1_4 _ h

end UnionClosedBoundary.FiniteMask
