import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_53_0 : ∀ q ∈ lpWires35_53_0, orbitChoiceFast tenOrbitShape35 lpAssume35_53 388 q := by decide +kernel
private theorem lpOrbitOk35_53_fast : ∀ q ∈ lpWires35_53, orbitChoiceFast tenOrbitShape35 lpAssume35_53 388 q := by
  intro q h
  exact lpOrbitChunk35_53_0 _ h

theorem lpOrbitOk35_53 : ∀ q ∈ lpWires35_53, orbitChoiceValid tenOrbitShape35 lpAssume35_53 388 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_53 388 q (by decide +kernel) (lpOrbitOk35_53_fast _ h)

end UnionClosedBoundary.FiniteMask
