import CardinalityTenOrbitCert133Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk133_1_0 : ∀ q ∈ lpWires133_1_0, orbitChoiceValid tenOrbitShape133 lpAssume133_1 193 q := by decide +kernel
private theorem lpOrbitChunk133_1_1 : ∀ q ∈ lpWires133_1_1, orbitChoiceValid tenOrbitShape133 lpAssume133_1 193 q := by decide +kernel
theorem lpOrbitOk133_1 : ∀ q ∈ lpWires133_1, orbitChoiceValid tenOrbitShape133 lpAssume133_1 193 q := by
  intro q h
  simp only [lpWires133_1,List.mem_append] at h
  rcases h with h|h
  · exact lpOrbitChunk133_1_0 _ h
  · exact lpOrbitChunk133_1_1 _ h

end UnionClosedBoundary.FiniteMask
