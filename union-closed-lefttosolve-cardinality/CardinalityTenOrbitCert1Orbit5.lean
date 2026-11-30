import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_5_0 : ∀ q ∈ lpWires1_5_0, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by decide +kernel
private theorem lpOrbitChunk1_5_1 : ∀ q ∈ lpWires1_5_1, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by decide +kernel
private theorem lpOrbitChunk1_5_2 : ∀ q ∈ lpWires1_5_2, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by decide +kernel
private theorem lpOrbitChunk1_5_3 : ∀ q ∈ lpWires1_5_3, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by decide +kernel
private theorem lpOrbitChunk1_5_4 : ∀ q ∈ lpWires1_5_4, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by decide +kernel
private theorem lpOrbitOk1_5_fast : ∀ q ∈ lpWires1_5, orbitChoiceFast tenOrbitShape1 lpAssume1_5 51 q := by
  intro q h
  simp only [lpWires1_5,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h
  · exact lpOrbitChunk1_5_0 _ h
  · exact lpOrbitChunk1_5_1 _ h
  · exact lpOrbitChunk1_5_2 _ h
  · exact lpOrbitChunk1_5_3 _ h
  · exact lpOrbitChunk1_5_4 _ h

theorem lpOrbitOk1_5 : ∀ q ∈ lpWires1_5, orbitChoiceValid tenOrbitShape1 lpAssume1_5 51 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape1 lpAssume1_5 51 q (by decide +kernel) (lpOrbitOk1_5_fast _ h)

end UnionClosedBoundary.FiniteMask
