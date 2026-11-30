import CardinalityTenOrbitCert322Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk322_5_0 : ∀ q ∈ lpWires322_5_0, orbitChoiceValid tenOrbitShape322 lpAssume322_5 200 q := by decide +kernel
private theorem lpOrbitChunk322_5_1 : ∀ q ∈ lpWires322_5_1, orbitChoiceValid tenOrbitShape322 lpAssume322_5 200 q := by decide +kernel
private theorem lpOrbitChunk322_5_2 : ∀ q ∈ lpWires322_5_2, orbitChoiceValid tenOrbitShape322 lpAssume322_5 200 q := by decide +kernel
theorem lpOrbitOk322_5 : ∀ q ∈ lpWires322_5, orbitChoiceValid tenOrbitShape322 lpAssume322_5 200 q := by
  intro q h
  simp only [lpWires322_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk322_5_0 _ h
  · exact lpOrbitChunk322_5_1 _ h
  · exact lpOrbitChunk322_5_2 _ h

end UnionClosedBoundary.FiniteMask
