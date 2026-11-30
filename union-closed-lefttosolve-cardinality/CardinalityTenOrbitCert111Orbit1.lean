import CardinalityTenOrbitCert111Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk111_1_0 : ∀ q ∈ lpWires111_1_0, orbitChoiceValid tenOrbitShape111 lpAssume111_1 201 q := by decide +kernel
private theorem lpOrbitChunk111_1_1 : ∀ q ∈ lpWires111_1_1, orbitChoiceValid tenOrbitShape111 lpAssume111_1 201 q := by decide +kernel
private theorem lpOrbitChunk111_1_2 : ∀ q ∈ lpWires111_1_2, orbitChoiceValid tenOrbitShape111 lpAssume111_1 201 q := by decide +kernel
theorem lpOrbitOk111_1 : ∀ q ∈ lpWires111_1, orbitChoiceValid tenOrbitShape111 lpAssume111_1 201 q := by
  intro q h
  simp only [lpWires111_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk111_1_0 _ h
  · exact lpOrbitChunk111_1_1 _ h
  · exact lpOrbitChunk111_1_2 _ h

end UnionClosedBoundary.FiniteMask
