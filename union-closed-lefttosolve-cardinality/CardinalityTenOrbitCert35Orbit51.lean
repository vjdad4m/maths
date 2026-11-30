import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_51_0 : ∀ q ∈ lpWires35_51_0, orbitChoiceFast tenOrbitShape35 lpAssume35_51 448 q := by decide +kernel
private theorem lpOrbitOk35_51_fast : ∀ q ∈ lpWires35_51, orbitChoiceFast tenOrbitShape35 lpAssume35_51 448 q := by
  intro q h
  exact lpOrbitChunk35_51_0 _ h

theorem lpOrbitOk35_51 : ∀ q ∈ lpWires35_51, orbitChoiceValid tenOrbitShape35 lpAssume35_51 448 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_51 448 q (by decide +kernel) (lpOrbitOk35_51_fast _ h)

end UnionClosedBoundary.FiniteMask
