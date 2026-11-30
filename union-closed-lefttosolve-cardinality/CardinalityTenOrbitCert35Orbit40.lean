import CardinalityTenOrbitCert35Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk35_40_0 : ∀ q ∈ lpWires35_40_0, orbitChoiceFast tenOrbitShape35 lpAssume35_40 704 q := by decide +kernel
private theorem lpOrbitOk35_40_fast : ∀ q ∈ lpWires35_40, orbitChoiceFast tenOrbitShape35 lpAssume35_40 704 q := by
  intro q h
  exact lpOrbitChunk35_40_0 _ h

theorem lpOrbitOk35_40 : ∀ q ∈ lpWires35_40, orbitChoiceValid tenOrbitShape35 lpAssume35_40 704 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape35 lpAssume35_40 704 q (by decide +kernel) (lpOrbitOk35_40_fast _ h)

end UnionClosedBoundary.FiniteMask
