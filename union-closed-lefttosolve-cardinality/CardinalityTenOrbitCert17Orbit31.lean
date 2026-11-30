import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_31_0 : ∀ q ∈ lpWires17_31_0, orbitChoiceFast tenOrbitShape17 lpAssume17_31 776 q := by decide +kernel
private theorem lpOrbitOk17_31_fast : ∀ q ∈ lpWires17_31, orbitChoiceFast tenOrbitShape17 lpAssume17_31 776 q := by
  intro q h
  exact lpOrbitChunk17_31_0 _ h

theorem lpOrbitOk17_31 : ∀ q ∈ lpWires17_31, orbitChoiceValid tenOrbitShape17 lpAssume17_31 776 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_31 776 q (by decide +kernel) (lpOrbitOk17_31_fast _ h)

end UnionClosedBoundary.FiniteMask
