import CardinalityTenOrbitCert126Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_1_0 : ∀ q ∈ lpWires126_1_0, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_1 : ∀ q ∈ lpWires126_1_1, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_2 : ∀ q ∈ lpWires126_1_2, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_3 : ∀ q ∈ lpWires126_1_3, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_4 : ∀ q ∈ lpWires126_1_4, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_5 : ∀ q ∈ lpWires126_1_5, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_6 : ∀ q ∈ lpWires126_1_6, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_7 : ∀ q ∈ lpWires126_1_7, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
private theorem lpOrbitChunk126_1_8 : ∀ q ∈ lpWires126_1_8, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by decide +kernel
theorem lpOrbitOk126_1 : ∀ q ∈ lpWires126_1, orbitChoiceValid tenOrbitShape126 lpAssume126_1 57 q := by
  intro q h
  simp only [lpWires126_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk126_1_0 _ h
  · exact lpOrbitChunk126_1_1 _ h
  · exact lpOrbitChunk126_1_2 _ h
  · exact lpOrbitChunk126_1_3 _ h
  · exact lpOrbitChunk126_1_4 _ h
  · exact lpOrbitChunk126_1_5 _ h
  · exact lpOrbitChunk126_1_6 _ h
  · exact lpOrbitChunk126_1_7 _ h
  · exact lpOrbitChunk126_1_8 _ h

end UnionClosedBoundary.FiniteMask
