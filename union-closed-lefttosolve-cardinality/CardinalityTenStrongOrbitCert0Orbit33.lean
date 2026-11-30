import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_33_0 : ∀ q ∈ lpWiress0_33_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_33 296 q := by decide +kernel
private theorem lpOrbitOks0_33_fast : ∀ q ∈ lpWiress0_33, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_33 296 q := by
  intro q h
  exact lpOrbitChunks0_33_0 _ h

theorem lpOrbitOks0_33 : ∀ q ∈ lpWiress0_33, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_33 296 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_33 296 q (by decide +kernel) (lpOrbitOks0_33_fast _ h)

end UnionClosedBoundary.FiniteMask
