import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_22_0 : ∀ q ∈ lpWires35_22_0, orbitChoiceFast tenOrbitShape35 lpAssume35_22 672 q := by decide +kernel
private theorem lpOrbitOk35_22_fast : ∀ q ∈ lpWires35_22, orbitChoiceFast tenOrbitShape35 lpAssume35_22 672 q := by
  intro q h
  exact lpOrbitChunk35_22_0 _ h

theorem lpOrbitOk35_22 : ∀ q ∈ lpWires35_22, orbitChoiceValid tenOrbitShape35 lpAssume35_22 672 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_22 672 q (by decide +kernel) (lpOrbitOk35_22_fast _ h)

end UnionClosedBoundary.FiniteMask
