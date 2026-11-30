import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_43_0 : ∀ q ∈ lpWires35_43_0, orbitChoiceFast tenOrbitShape35 lpAssume35_43 644 q := by decide +kernel
private theorem lpOrbitOk35_43_fast : ∀ q ∈ lpWires35_43, orbitChoiceFast tenOrbitShape35 lpAssume35_43 644 q := by
  intro q h
  exact lpOrbitChunk35_43_0 _ h

theorem lpOrbitOk35_43 : ∀ q ∈ lpWires35_43, orbitChoiceValid tenOrbitShape35 lpAssume35_43 644 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_43 644 q (by decide +kernel) (lpOrbitOk35_43_fast _ h)

end UnionClosedBoundary.FiniteMask
