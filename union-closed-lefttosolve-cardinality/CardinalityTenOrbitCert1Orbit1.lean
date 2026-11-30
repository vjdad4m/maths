import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_1_0 : ∀ q ∈ lpWires1_1_0, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_1 : ∀ q ∈ lpWires1_1_1, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_2 : ∀ q ∈ lpWires1_1_2, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_3 : ∀ q ∈ lpWires1_1_3, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_4 : ∀ q ∈ lpWires1_1_4, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_5 : ∀ q ∈ lpWires1_1_5, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_6 : ∀ q ∈ lpWires1_1_6, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_7 : ∀ q ∈ lpWires1_1_7, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitChunk1_1_8 : ∀ q ∈ lpWires1_1_8, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by decide +kernel
private theorem lpOrbitOk1_1_fast : ∀ q ∈ lpWires1_1, orbitChoiceFast tenOrbitShape1 lpAssume1_1 15 q := by
  intro q h
  simp only [lpWires1_1,List.mem_append,or_assoc] at h
  rcases h with h|h|h|h|h|h|h|h|h
  · exact lpOrbitChunk1_1_0 _ h
  · exact lpOrbitChunk1_1_1 _ h
  · exact lpOrbitChunk1_1_2 _ h
  · exact lpOrbitChunk1_1_3 _ h
  · exact lpOrbitChunk1_1_4 _ h
  · exact lpOrbitChunk1_1_5 _ h
  · exact lpOrbitChunk1_1_6 _ h
  · exact lpOrbitChunk1_1_7 _ h
  · exact lpOrbitChunk1_1_8 _ h

theorem lpOrbitOk1_1 : ∀ q ∈ lpWires1_1, orbitChoiceValid tenOrbitShape1 lpAssume1_1 15 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape1 lpAssume1_1 15 q (by decide +kernel) (lpOrbitOk1_1_fast _ h)

end UnionClosedBoundary.FiniteMask
