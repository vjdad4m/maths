import CardinalityTenOrbitCert67Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_1_0 : ∀ q ∈ lpWires67_1_0, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_1 : ∀ q ∈ lpWires67_1_1, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_2 : ∀ q ∈ lpWires67_1_2, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_3 : ∀ q ∈ lpWires67_1_3, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_4 : ∀ q ∈ lpWires67_1_4, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_5 : ∀ q ∈ lpWires67_1_5, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_6 : ∀ q ∈ lpWires67_1_6, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
private theorem lpOrbitChunk67_1_7 : ∀ q ∈ lpWires67_1_7, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by decide +kernel
theorem lpOrbitOk67_1 : ∀ q ∈ lpWires67_1, orbitChoiceValid tenOrbitShape67 lpAssume67_1 113 q := by
  intro q h
  simp only [lpWires67_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk67_1_0 _ h
  · exact lpOrbitChunk67_1_1 _ h
  · exact lpOrbitChunk67_1_2 _ h
  · exact lpOrbitChunk67_1_3 _ h
  · exact lpOrbitChunk67_1_4 _ h
  · exact lpOrbitChunk67_1_5 _ h
  · exact lpOrbitChunk67_1_6 _ h
  · exact lpOrbitChunk67_1_7 _ h

end UnionClosedBoundary.FiniteMask
