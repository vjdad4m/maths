import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_20_0 : ∀ q ∈ lpWires35_20_0, orbitChoiceFast tenOrbitShape35 lpAssume35_20 552 q := by decide +kernel
private theorem lpOrbitOk35_20_fast : ∀ q ∈ lpWires35_20, orbitChoiceFast tenOrbitShape35 lpAssume35_20 552 q := by
  intro q h
  exact lpOrbitChunk35_20_0 _ h

theorem lpOrbitOk35_20 : ∀ q ∈ lpWires35_20, orbitChoiceValid tenOrbitShape35 lpAssume35_20 552 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_20 552 q (by decide +kernel) (lpOrbitOk35_20_fast _ h)

end UnionClosedBoundary.FiniteMask
