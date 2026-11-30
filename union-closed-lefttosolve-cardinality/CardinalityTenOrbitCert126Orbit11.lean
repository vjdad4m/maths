import CardinalityTenOrbitCert126Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_11_0 : ∀ q ∈ lpWires126_11_0, orbitChoiceValid tenOrbitShape126 lpAssume126_11 408 q := by decide +kernel
private theorem lpOrbitChunk126_11_1 : ∀ q ∈ lpWires126_11_1, orbitChoiceValid tenOrbitShape126 lpAssume126_11 408 q := by decide +kernel
private theorem lpOrbitChunk126_11_2 : ∀ q ∈ lpWires126_11_2, orbitChoiceValid tenOrbitShape126 lpAssume126_11 408 q := by decide +kernel
theorem lpOrbitOk126_11 : ∀ q ∈ lpWires126_11, orbitChoiceValid tenOrbitShape126 lpAssume126_11 408 q := by
  intro q h
  simp only [lpWires126_11,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk126_11_0 _ h
  · exact lpOrbitChunk126_11_1 _ h
  · exact lpOrbitChunk126_11_2 _ h

end UnionClosedBoundary.FiniteMask
