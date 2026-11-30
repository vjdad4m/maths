import CardinalityTenOrbitCert67Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_13_0 : ∀ q ∈ lpWires67_13_0, orbitChoiceValid tenOrbitShape67 lpAssume67_13 149 q := by decide +kernel
private theorem lpOrbitChunk67_13_1 : ∀ q ∈ lpWires67_13_1, orbitChoiceValid tenOrbitShape67 lpAssume67_13 149 q := by decide +kernel
private theorem lpOrbitChunk67_13_2 : ∀ q ∈ lpWires67_13_2, orbitChoiceValid tenOrbitShape67 lpAssume67_13 149 q := by decide +kernel
theorem lpOrbitOk67_13 : ∀ q ∈ lpWires67_13, orbitChoiceValid tenOrbitShape67 lpAssume67_13 149 q := by
  intro q h
  simp only [lpWires67_13,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk67_13_0 _ h
  · exact lpOrbitChunk67_13_1 _ h
  · exact lpOrbitChunk67_13_2 _ h

end UnionClosedBoundary.FiniteMask
