import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_23_0 : ∀ q ∈ lpWires35_23_0, orbitChoiceFast tenOrbitShape35 lpAssume35_23 548 q := by decide +kernel
private theorem lpOrbitOk35_23_fast : ∀ q ∈ lpWires35_23, orbitChoiceFast tenOrbitShape35 lpAssume35_23 548 q := by
  intro q h
  exact lpOrbitChunk35_23_0 _ h

theorem lpOrbitOk35_23 : ∀ q ∈ lpWires35_23, orbitChoiceValid tenOrbitShape35 lpAssume35_23 548 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_23 548 q (by decide +kernel) (lpOrbitOk35_23_fast _ h)

end UnionClosedBoundary.FiniteMask
