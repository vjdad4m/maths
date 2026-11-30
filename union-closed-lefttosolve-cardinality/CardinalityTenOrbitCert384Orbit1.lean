import CardinalityTenOrbitCert384Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk384_1_0 : ∀ q ∈ lpWires384_1_0, orbitChoiceValid tenOrbitShape384 lpAssume384_1 98 q := by decide +kernel
private theorem lpOrbitChunk384_1_1 : ∀ q ∈ lpWires384_1_1, orbitChoiceValid tenOrbitShape384 lpAssume384_1 98 q := by decide +kernel
private theorem lpOrbitChunk384_1_2 : ∀ q ∈ lpWires384_1_2, orbitChoiceValid tenOrbitShape384 lpAssume384_1 98 q := by decide +kernel
private theorem lpOrbitChunk384_1_3 : ∀ q ∈ lpWires384_1_3, orbitChoiceValid tenOrbitShape384 lpAssume384_1 98 q := by decide +kernel
theorem lpOrbitOk384_1 : ∀ q ∈ lpWires384_1, orbitChoiceValid tenOrbitShape384 lpAssume384_1 98 q := by
  intro q h
  simp only [lpWires384_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h
  · exact lpOrbitChunk384_1_0 _ h
  · exact lpOrbitChunk384_1_1 _ h
  · exact lpOrbitChunk384_1_2 _ h
  · exact lpOrbitChunk384_1_3 _ h

end UnionClosedBoundary.FiniteMask
