import CardinalityTenOrbitCert17Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk17_16_0 : ∀ q ∈ lpWires17_16_0, orbitChoiceFast tenOrbitShape17 lpAssume17_16 769 q := by decide +kernel
private theorem lpOrbitOk17_16_fast : ∀ q ∈ lpWires17_16, orbitChoiceFast tenOrbitShape17 lpAssume17_16 769 q := by
  intro q h
  exact lpOrbitChunk17_16_0 _ h

theorem lpOrbitOk17_16 : ∀ q ∈ lpWires17_16, orbitChoiceValid tenOrbitShape17 lpAssume17_16 769 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape17 lpAssume17_16 769 q (by decide +kernel) (lpOrbitOk17_16_fast _ h)

end UnionClosedBoundary.FiniteMask
