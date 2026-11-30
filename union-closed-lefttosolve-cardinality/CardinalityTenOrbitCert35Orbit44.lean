import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_44_0 : ∀ q ∈ lpWires35_44_0, orbitChoiceFast tenOrbitShape35 lpAssume35_44 642 q := by decide +kernel
private theorem lpOrbitOk35_44_fast : ∀ q ∈ lpWires35_44, orbitChoiceFast tenOrbitShape35 lpAssume35_44 642 q := by
  intro q h
  exact lpOrbitChunk35_44_0 _ h

theorem lpOrbitOk35_44 : ∀ q ∈ lpWires35_44, orbitChoiceValid tenOrbitShape35 lpAssume35_44 642 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_44 642 q (by decide +kernel) (lpOrbitOk35_44_fast _ h)

end UnionClosedBoundary.FiniteMask
