import CardinalityTenOrbitCert364Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk364_7_0 : ∀ q ∈ lpWires364_7_0, orbitChoiceValid tenOrbitShape364 lpAssume364_7 400 q := by decide +kernel
private theorem lpOrbitChunk364_7_1 : ∀ q ∈ lpWires364_7_1, orbitChoiceValid tenOrbitShape364 lpAssume364_7 400 q := by decide +kernel
theorem lpOrbitOk364_7 : ∀ q ∈ lpWires364_7, orbitChoiceValid tenOrbitShape364 lpAssume364_7 400 q := by
  intro q h
  simp only [lpWires364_7,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk364_7_0 _ h
  · exact lpOrbitChunk364_7_1 _ h

end UnionClosedBoundary.FiniteMask
