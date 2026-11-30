import CardinalityTenOrbitCert118Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk118_2_0 : ∀ q ∈ lpWires118_2_0, orbitChoiceValid tenOrbitShape118 lpAssume118_2 393 q := by decide +kernel
private theorem lpOrbitChunk118_2_1 : ∀ q ∈ lpWires118_2_1, orbitChoiceValid tenOrbitShape118 lpAssume118_2 393 q := by decide +kernel
private theorem lpOrbitChunk118_2_2 : ∀ q ∈ lpWires118_2_2, orbitChoiceValid tenOrbitShape118 lpAssume118_2 393 q := by decide +kernel
theorem lpOrbitOk118_2 : ∀ q ∈ lpWires118_2, orbitChoiceValid tenOrbitShape118 lpAssume118_2 393 q := by
  intro q h
  simp only [lpWires118_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk118_2_0 _ h
  · exact lpOrbitChunk118_2_1 _ h
  · exact lpOrbitChunk118_2_2 _ h

end UnionClosedBoundary.FiniteMask
