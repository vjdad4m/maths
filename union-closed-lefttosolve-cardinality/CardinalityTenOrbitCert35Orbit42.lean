import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_42_0 : ∀ q ∈ lpWires35_42_0, orbitChoiceFast tenOrbitShape35 lpAssume35_42 648 q := by decide +kernel
private theorem lpOrbitOk35_42_fast : ∀ q ∈ lpWires35_42, orbitChoiceFast tenOrbitShape35 lpAssume35_42 648 q := by
  intro q h
  exact lpOrbitChunk35_42_0 _ h

theorem lpOrbitOk35_42 : ∀ q ∈ lpWires35_42, orbitChoiceValid tenOrbitShape35 lpAssume35_42 648 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_42 648 q (by decide +kernel) (lpOrbitOk35_42_fast _ h)

end UnionClosedBoundary.FiniteMask
