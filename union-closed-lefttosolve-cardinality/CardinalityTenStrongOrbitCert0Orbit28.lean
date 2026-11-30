import CardinalityTenStrongOrbitCert0Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunks0_28_0 : ∀ q ∈ lpWiress0_28_0, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_28 648 q := by decide +kernel
private theorem lpOrbitOks0_28_fast : ∀ q ∈ lpWiress0_28, orbitChoiceFast tenStrongOrbitShape0 lpAssumes0_28 648 q := by
  intro q h
  exact lpOrbitChunks0_28_0 _ h

theorem lpOrbitOks0_28 : ∀ q ∈ lpWiress0_28, orbitChoiceValid tenStrongOrbitShape0 lpAssumes0_28 648 q := by
  intro q h
  exact orbitChoiceFast_sound tenStrongOrbitShape0 lpAssumes0_28 648 q (by decide +kernel) (lpOrbitOks0_28_fast _ h)

end UnionClosedBoundary.FiniteMask
