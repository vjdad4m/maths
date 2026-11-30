import CardinalityTenOrbitCert34Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk34_2_0 : ∀ q ∈ lpWires34_2_0, orbitChoiceValid tenOrbitShape34 lpAssume34_2 99 q := by decide +kernel
private theorem lpOrbitChunk34_2_1 : ∀ q ∈ lpWires34_2_1, orbitChoiceValid tenOrbitShape34 lpAssume34_2 99 q := by decide +kernel
private theorem lpOrbitChunk34_2_2 : ∀ q ∈ lpWires34_2_2, orbitChoiceValid tenOrbitShape34 lpAssume34_2 99 q := by decide +kernel
theorem lpOrbitOk34_2 : ∀ q ∈ lpWires34_2, orbitChoiceValid tenOrbitShape34 lpAssume34_2 99 q := by
  intro q h
  simp only [lpWires34_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk34_2_0 _ h
  · exact lpOrbitChunk34_2_1 _ h
  · exact lpOrbitChunk34_2_2 _ h

end UnionClosedBoundary.FiniteMask
