import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_6_0 : ∀ q ∈ lpWires1_6_0, orbitChoiceFast tenOrbitShape1 lpAssume1_6 49 q := by decide +kernel
private theorem lpOrbitChunk1_6_1 : ∀ q ∈ lpWires1_6_1, orbitChoiceFast tenOrbitShape1 lpAssume1_6 49 q := by decide +kernel
private theorem lpOrbitChunk1_6_2 : ∀ q ∈ lpWires1_6_2, orbitChoiceFast tenOrbitShape1 lpAssume1_6 49 q := by decide +kernel
private theorem lpOrbitOk1_6_fast : ∀ q ∈ lpWires1_6, orbitChoiceFast tenOrbitShape1 lpAssume1_6 49 q := by
  intro q h
  simp only [lpWires1_6,List.mem_append,or_assoc] at h
  rcases h with h|h|h
  · exact lpOrbitChunk1_6_0 _ h
  · exact lpOrbitChunk1_6_1 _ h
  · exact lpOrbitChunk1_6_2 _ h

theorem lpOrbitOk1_6 : ∀ q ∈ lpWires1_6, orbitChoiceValid tenOrbitShape1 lpAssume1_6 49 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape1 lpAssume1_6 49 q (by decide +kernel) (lpOrbitOk1_6_fast _ h)

end UnionClosedBoundary.FiniteMask
