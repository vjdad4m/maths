import CardinalityTenOrbitCert228Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk228_1_0 : ∀ q ∈ lpWires228_1_0, orbitChoiceValid tenOrbitShape228 lpAssume228_1 28 q := by decide +kernel
private theorem lpOrbitChunk228_1_1 : ∀ q ∈ lpWires228_1_1, orbitChoiceValid tenOrbitShape228 lpAssume228_1 28 q := by decide +kernel
private theorem lpOrbitChunk228_1_2 : ∀ q ∈ lpWires228_1_2, orbitChoiceValid tenOrbitShape228 lpAssume228_1 28 q := by decide +kernel
theorem lpOrbitOk228_1 : ∀ q ∈ lpWires228_1, orbitChoiceValid tenOrbitShape228 lpAssume228_1 28 q := by
  intro q h
  simp only [lpWires228_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk228_1_0 _ h
  · exact lpOrbitChunk228_1_1 _ h
  · exact lpOrbitChunk228_1_2 _ h

end UnionClosedBoundary.FiniteMask
