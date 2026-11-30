import CardinalityTenOrbitCert364Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk364_3_0 : ∀ q ∈ lpWires364_3_0, orbitChoiceValid tenOrbitShape364 lpAssume364_3 112 q := by decide +kernel
private theorem lpOrbitChunk364_3_1 : ∀ q ∈ lpWires364_3_1, orbitChoiceValid tenOrbitShape364 lpAssume364_3 112 q := by decide +kernel
private theorem lpOrbitChunk364_3_2 : ∀ q ∈ lpWires364_3_2, orbitChoiceValid tenOrbitShape364 lpAssume364_3 112 q := by decide +kernel
theorem lpOrbitOk364_3 : ∀ q ∈ lpWires364_3, orbitChoiceValid tenOrbitShape364 lpAssume364_3 112 q := by
  intro q h
  simp only [lpWires364_3,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk364_3_0 _ h
  · exact lpOrbitChunk364_3_1 _ h
  · exact lpOrbitChunk364_3_2 _ h

end UnionClosedBoundary.FiniteMask
