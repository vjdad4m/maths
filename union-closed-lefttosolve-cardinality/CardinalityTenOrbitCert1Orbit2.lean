import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_2_0 : ∀ q ∈ lpWires1_2_0, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_1 : ∀ q ∈ lpWires1_2_1, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_2 : ∀ q ∈ lpWires1_2_2, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_3 : ∀ q ∈ lpWires1_2_3, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_4 : ∀ q ∈ lpWires1_2_4, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_5 : ∀ q ∈ lpWires1_2_5, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitChunk1_2_6 : ∀ q ∈ lpWires1_2_6, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by decide +kernel
private theorem lpOrbitOk1_2_fast : ∀ q ∈ lpWires1_2, orbitChoiceFast tenOrbitShape1 lpAssume1_2 7 q := by
  intro q h
  simp only [lpWires1_2,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h
  · exact lpOrbitChunk1_2_0 _ h
  · exact lpOrbitChunk1_2_1 _ h
  · exact lpOrbitChunk1_2_2 _ h
  · exact lpOrbitChunk1_2_3 _ h
  · exact lpOrbitChunk1_2_4 _ h
  · exact lpOrbitChunk1_2_5 _ h
  · exact lpOrbitChunk1_2_6 _ h

theorem lpOrbitOk1_2 : ∀ q ∈ lpWires1_2, orbitChoiceValid tenOrbitShape1 lpAssume1_2 7 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape1 lpAssume1_2 7 q (by decide +kernel) (lpOrbitOk1_2_fast _ h)

end UnionClosedBoundary.FiniteMask
