import CardinalityTenOrbitCert322Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk322_2_0 : ∀ q ∈ lpWires322_2_0, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by decide +kernel
private theorem lpOrbitChunk322_2_1 : ∀ q ∈ lpWires322_2_1, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by decide +kernel
private theorem lpOrbitChunk322_2_2 : ∀ q ∈ lpWires322_2_2, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by decide +kernel
private theorem lpOrbitChunk322_2_3 : ∀ q ∈ lpWires322_2_3, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by decide +kernel
private theorem lpOrbitChunk322_2_4 : ∀ q ∈ lpWires322_2_4, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by decide +kernel
theorem lpOrbitOk322_2 : ∀ q ∈ lpWires322_2, orbitChoiceValid tenOrbitShape322 lpAssume322_2 120 q := by
  intro q h
  simp only [lpWires322_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk322_2_0 _ h
  · exact lpOrbitChunk322_2_1 _ h
  · exact lpOrbitChunk322_2_2 _ h
  · exact lpOrbitChunk322_2_3 _ h
  · exact lpOrbitChunk322_2_4 _ h

end UnionClosedBoundary.FiniteMask
