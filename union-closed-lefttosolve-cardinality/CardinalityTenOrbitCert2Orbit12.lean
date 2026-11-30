import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_12_0 : ∀ q ∈ lpWires2_12_0, orbitChoiceFast tenOrbitShape2 lpAssume2_12 84 q := by decide +kernel
private theorem lpOrbitOk2_12_fast : ∀ q ∈ lpWires2_12, orbitChoiceFast tenOrbitShape2 lpAssume2_12 84 q := by
  intro q h
  exact lpOrbitChunk2_12_0 _ h

theorem lpOrbitOk2_12 : ∀ q ∈ lpWires2_12, orbitChoiceValid tenOrbitShape2 lpAssume2_12 84 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_12 84 q (by decide +kernel) (lpOrbitOk2_12_fast _ h)

end UnionClosedBoundary.FiniteMask
