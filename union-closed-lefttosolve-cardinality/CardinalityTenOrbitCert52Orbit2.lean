import CardinalityTenOrbitCert52Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk52_2_0 : ∀ q ∈ lpWires52_2_0, orbitChoiceValid tenOrbitShape52 lpAssume52_2 195 q := by decide +kernel
private theorem lpOrbitChunk52_2_1 : ∀ q ∈ lpWires52_2_1, orbitChoiceValid tenOrbitShape52 lpAssume52_2 195 q := by decide +kernel
private theorem lpOrbitChunk52_2_2 : ∀ q ∈ lpWires52_2_2, orbitChoiceValid tenOrbitShape52 lpAssume52_2 195 q := by decide +kernel
theorem lpOrbitOk52_2 : ∀ q ∈ lpWires52_2, orbitChoiceValid tenOrbitShape52 lpAssume52_2 195 q := by
  intro q h
  simp only [lpWires52_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk52_2_0 _ h
  · exact lpOrbitChunk52_2_1 _ h
  · exact lpOrbitChunk52_2_2 _ h

end UnionClosedBoundary.FiniteMask
