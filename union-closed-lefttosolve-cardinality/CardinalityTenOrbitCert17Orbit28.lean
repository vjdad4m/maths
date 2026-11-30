import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_28_0 : ∀ q ∈ lpWires17_28_0, orbitChoiceFast tenOrbitShape17 lpAssume17_28 772 q := by decide +kernel
private theorem lpOrbitOk17_28_fast : ∀ q ∈ lpWires17_28, orbitChoiceFast tenOrbitShape17 lpAssume17_28 772 q := by
  intro q h
  exact lpOrbitChunk17_28_0 _ h

theorem lpOrbitOk17_28 : ∀ q ∈ lpWires17_28, orbitChoiceValid tenOrbitShape17 lpAssume17_28 772 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_28 772 q (by decide +kernel) (lpOrbitOk17_28_fast _ h)

end UnionClosedBoundary.FiniteMask
