import CardinalityTenOrbitCert126Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_13_0 : ∀ q ∈ lpWires126_13_0, orbitChoiceValid tenOrbitShape126 lpAssume126_13 409 q := by decide +kernel
private theorem lpOrbitChunk126_13_1 : ∀ q ∈ lpWires126_13_1, orbitChoiceValid tenOrbitShape126 lpAssume126_13 409 q := by decide +kernel
private theorem lpOrbitChunk126_13_2 : ∀ q ∈ lpWires126_13_2, orbitChoiceValid tenOrbitShape126 lpAssume126_13 409 q := by decide +kernel
theorem lpOrbitOk126_13 : ∀ q ∈ lpWires126_13, orbitChoiceValid tenOrbitShape126 lpAssume126_13 409 q := by
  intro q h
  simp only [lpWires126_13,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_13_0 _ h
  · exact lpOrbitChunk126_13_1 _ h
  · exact lpOrbitChunk126_13_2 _ h

end UnionClosedBoundary.FiniteMask
