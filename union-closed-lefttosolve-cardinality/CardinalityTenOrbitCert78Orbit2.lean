import CardinalityTenOrbitCert78Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk78_2_0 : ∀ q ∈ lpWires78_2_0, orbitChoiceValid tenOrbitShape78 lpAssume78_2 225 q := by decide +kernel
private theorem lpOrbitChunk78_2_1 : ∀ q ∈ lpWires78_2_1, orbitChoiceValid tenOrbitShape78 lpAssume78_2 225 q := by decide +kernel
private theorem lpOrbitChunk78_2_2 : ∀ q ∈ lpWires78_2_2, orbitChoiceValid tenOrbitShape78 lpAssume78_2 225 q := by decide +kernel
private theorem lpOrbitChunk78_2_3 : ∀ q ∈ lpWires78_2_3, orbitChoiceValid tenOrbitShape78 lpAssume78_2 225 q := by decide +kernel
theorem lpOrbitOk78_2 : ∀ q ∈ lpWires78_2, orbitChoiceValid tenOrbitShape78 lpAssume78_2 225 q := by
  intro q h
  simp only [lpWires78_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h
  · exact lpOrbitChunk78_2_0 _ h
  · exact lpOrbitChunk78_2_1 _ h
  · exact lpOrbitChunk78_2_2 _ h
  · exact lpOrbitChunk78_2_3 _ h

end UnionClosedBoundary.FiniteMask
