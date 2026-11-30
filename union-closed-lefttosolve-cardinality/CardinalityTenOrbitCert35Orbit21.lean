import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_21_0 : ∀ q ∈ lpWires35_21_0, orbitChoiceFast tenOrbitShape35 lpAssume35_21 800 q := by decide +kernel
private theorem lpOrbitOk35_21_fast : ∀ q ∈ lpWires35_21, orbitChoiceFast tenOrbitShape35 lpAssume35_21 800 q := by
  intro q h
  exact lpOrbitChunk35_21_0 _ h

theorem lpOrbitOk35_21 : ∀ q ∈ lpWires35_21, orbitChoiceValid tenOrbitShape35 lpAssume35_21 800 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_21 800 q (by decide +kernel) (lpOrbitOk35_21_fast _ h)

end UnionClosedBoundary.FiniteMask
