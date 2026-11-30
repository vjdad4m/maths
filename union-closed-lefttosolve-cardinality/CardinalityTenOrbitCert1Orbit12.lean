import CardinalityTenOrbitCert1Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk1_12_0 : ∀ q ∈ lpWires1_12_0, orbitChoiceFast tenOrbitShape1 lpAssume1_12 84 q := by decide +kernel
private theorem lpOrbitOk1_12_fast : ∀ q ∈ lpWires1_12, orbitChoiceFast tenOrbitShape1 lpAssume1_12 84 q := by
  intro q h
  exact lpOrbitChunk1_12_0 _ h

theorem lpOrbitOk1_12 : ∀ q ∈ lpWires1_12, orbitChoiceValid tenOrbitShape1 lpAssume1_12 84 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape1 lpAssume1_12 84 q (by decide +kernel) (lpOrbitOk1_12_fast _ h)

end UnionClosedBoundary.FiniteMask
