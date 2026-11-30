import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_32_0 : ∀ q ∈ lpWiress0_32_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_32 328 q := by decide +kernel
private theorem lpOrbitOks0_32_fast : ∀ q ∈ lpWiress0_32, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_32 328 q := by
  intro q h
  exact lpOrbitChunks0_32_0 _ h

theorem lpOrbitOks0_32 : ∀ q ∈ lpWiress0_32, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_32 328 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_32 328 q (by decide +kernel) (lpOrbitOks0_32_fast _ h)

end UnionClosedBoundary.FiniteMask
