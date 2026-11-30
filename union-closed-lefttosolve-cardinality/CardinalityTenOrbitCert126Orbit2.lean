import CardinalityTenOrbitCert126Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_2_0 : ∀ q ∈ lpWires126_2_0, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_1 : ∀ q ∈ lpWires126_2_1, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_2 : ∀ q ∈ lpWires126_2_2, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_3 : ∀ q ∈ lpWires126_2_3, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_4 : ∀ q ∈ lpWires126_2_4, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_5 : ∀ q ∈ lpWires126_2_5, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_6 : ∀ q ∈ lpWires126_2_6, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_7 : ∀ q ∈ lpWires126_2_7, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
private theorem lpOrbitChunk126_2_8 : ∀ q ∈ lpWires126_2_8, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by decide +kernel
theorem lpOrbitOk126_2 : ∀ q ∈ lpWires126_2, orbitChoiceValid tenOrbitShape126 lpAssume126_2 121 q := by
  intro q h
  simp only [lpWires126_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk126_2_0 _ h
  · exact lpOrbitChunk126_2_1 _ h
  · exact lpOrbitChunk126_2_2 _ h
  · exact lpOrbitChunk126_2_3 _ h
  · exact lpOrbitChunk126_2_4 _ h
  · exact lpOrbitChunk126_2_5 _ h
  · exact lpOrbitChunk126_2_6 _ h
  · exact lpOrbitChunk126_2_7 _ h
  · exact lpOrbitChunk126_2_8 _ h

end UnionClosedBoundary.FiniteMask
