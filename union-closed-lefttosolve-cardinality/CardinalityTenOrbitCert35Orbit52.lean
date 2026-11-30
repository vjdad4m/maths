import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_52_0 : ∀ q ∈ lpWires35_52_0, orbitChoiceFast tenOrbitShape35 lpAssume35_52 416 q := by decide +kernel
private theorem lpOrbitOk35_52_fast : ∀ q ∈ lpWires35_52, orbitChoiceFast tenOrbitShape35 lpAssume35_52 416 q := by
  intro q h
  exact lpOrbitChunk35_52_0 _ h

theorem lpOrbitOk35_52 : ∀ q ∈ lpWires35_52, orbitChoiceValid tenOrbitShape35 lpAssume35_52 416 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_52 416 q (by decide +kernel) (lpOrbitOk35_52_fast _ h)

end UnionClosedBoundary.FiniteMask
