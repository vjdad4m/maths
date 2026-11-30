import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_40_0 : ∀ q ∈ lpWires126_40_0, orbitChoiceFast tenOrbitShape126 lpAssume126_40 360 q := by decide +kernel
private theorem lpOrbitOk126_40_fast : ∀ q ∈ lpWires126_40, orbitChoiceFast tenOrbitShape126 lpAssume126_40 360 q := by
  intro q h
  exact lpOrbitChunk126_40_0 _ h

theorem lpOrbitOk126_40 : ∀ q ∈ lpWires126_40, orbitChoiceValid tenOrbitShape126 lpAssume126_40 360 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_40 360 q (by decide +kernel) (lpOrbitOk126_40_fast _ h)

end UnionClosedBoundary.FiniteMask
