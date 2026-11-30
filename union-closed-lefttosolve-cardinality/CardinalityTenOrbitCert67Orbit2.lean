import CardinalityTenOrbitCert67Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk67_2_0 : ∀ q ∈ lpWires67_2_0, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_1 : ∀ q ∈ lpWires67_2_1, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_2 : ∀ q ∈ lpWires67_2_2, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_3 : ∀ q ∈ lpWires67_2_3, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_4 : ∀ q ∈ lpWires67_2_4, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_5 : ∀ q ∈ lpWires67_2_5, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_6 : ∀ q ∈ lpWires67_2_6, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
private theorem lpOrbitChunk67_2_7 : ∀ q ∈ lpWires67_2_7, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by decide +kernel
theorem lpOrbitOk67_2 : ∀ q ∈ lpWires67_2, orbitChoiceValid tenOrbitShape67 lpAssume67_2 115 q := by
  intro q h
  simp only [lpWires67_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact lpOrbitChunk67_2_0 _ h
  · exact lpOrbitChunk67_2_1 _ h
  · exact lpOrbitChunk67_2_2 _ h
  · exact lpOrbitChunk67_2_3 _ h
  · exact lpOrbitChunk67_2_4 _ h
  · exact lpOrbitChunk67_2_5 _ h
  · exact lpOrbitChunk67_2_6 _ h
  · exact lpOrbitChunk67_2_7 _ h

end UnionClosedBoundary.FiniteMask
