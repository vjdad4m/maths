import CardinalityTenOrbitCert364Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk364_1_0 : ∀ q ∈ lpWires364_1_0, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by decide +kernel
private theorem lpOrbitChunk364_1_1 : ∀ q ∈ lpWires364_1_1, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by decide +kernel
private theorem lpOrbitChunk364_1_2 : ∀ q ∈ lpWires364_1_2, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by decide +kernel
private theorem lpOrbitChunk364_1_3 : ∀ q ∈ lpWires364_1_3, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by decide +kernel
private theorem lpOrbitChunk364_1_4 : ∀ q ∈ lpWires364_1_4, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by decide +kernel
theorem lpOrbitOk364_1 : ∀ q ∈ lpWires364_1, orbitChoiceValid tenOrbitShape364 lpAssume364_1 114 q := by
  intro q h
  simp only [lpWires364_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk364_1_0 _ h
  · exact lpOrbitChunk364_1_1 _ h
  · exact lpOrbitChunk364_1_2 _ h
  · exact lpOrbitChunk364_1_3 _ h
  · exact lpOrbitChunk364_1_4 _ h

end UnionClosedBoundary.FiniteMask
