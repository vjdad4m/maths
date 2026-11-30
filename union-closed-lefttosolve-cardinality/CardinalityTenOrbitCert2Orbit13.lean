import CardinalityTenOrbitCert2Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk2_13_0 : ∀ q ∈ lpWires2_13_0, orbitChoiceFast tenOrbitShape2 lpAssume2_13 81 q := by decide +kernel
private theorem lpOrbitOk2_13_fast : ∀ q ∈ lpWires2_13, orbitChoiceFast tenOrbitShape2 lpAssume2_13 81 q := by
  intro q h
  exact lpOrbitChunk2_13_0 _ h

theorem lpOrbitOk2_13 : ∀ q ∈ lpWires2_13, orbitChoiceValid tenOrbitShape2 lpAssume2_13 81 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape2 lpAssume2_13 81 q (by decide +kernel) (lpOrbitOk2_13_fast _ h)

end UnionClosedBoundary.FiniteMask
