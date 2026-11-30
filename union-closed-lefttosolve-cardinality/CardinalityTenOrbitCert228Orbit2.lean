import CardinalityTenOrbitCert228Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk228_2_0 : ∀ q ∈ lpWires228_2_0, orbitChoiceValid tenOrbitShape228 lpAssume228_2 29 q := by decide +kernel
private theorem lpOrbitChunk228_2_1 : ∀ q ∈ lpWires228_2_1, orbitChoiceValid tenOrbitShape228 lpAssume228_2 29 q := by decide +kernel
private theorem lpOrbitChunk228_2_2 : ∀ q ∈ lpWires228_2_2, orbitChoiceValid tenOrbitShape228 lpAssume228_2 29 q := by decide +kernel
theorem lpOrbitOk228_2 : ∀ q ∈ lpWires228_2, orbitChoiceValid tenOrbitShape228 lpAssume228_2 29 q := by
  intro q h
  simp only [lpWires228_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk228_2_0 _ h
  · exact lpOrbitChunk228_2_1 _ h
  · exact lpOrbitChunk228_2_2 _ h

end UnionClosedBoundary.FiniteMask
