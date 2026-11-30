import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_55_0 : ∀ q ∈ lpWires35_55_0, orbitChoiceFast tenOrbitShape35 lpAssume35_55 385 q := by decide +kernel
private theorem lpOrbitOk35_55_fast : ∀ q ∈ lpWires35_55, orbitChoiceFast tenOrbitShape35 lpAssume35_55 385 q := by
  intro q h
  exact lpOrbitChunk35_55_0 _ h

theorem lpOrbitOk35_55 : ∀ q ∈ lpWires35_55, orbitChoiceValid tenOrbitShape35 lpAssume35_55 385 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_55 385 q (by decide +kernel) (lpOrbitOk35_55_fast _ h)

end UnionClosedBoundary.FiniteMask
