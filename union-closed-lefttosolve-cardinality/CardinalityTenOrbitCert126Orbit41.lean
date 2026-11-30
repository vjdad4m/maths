import CardinalityTenOrbitCert126Data
import CardinalityTenOrbitPackedCheck

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk126_41_0 : ∀ q ∈ lpWires126_41_0, orbitChoiceFast tenOrbitShape126 lpAssume126_41 330 q := by decide +kernel
private theorem lpOrbitOk126_41_fast : ∀ q ∈ lpWires126_41, orbitChoiceFast tenOrbitShape126 lpAssume126_41 330 q := by
  intro q h
  exact lpOrbitChunk126_41_0 _ h

theorem lpOrbitOk126_41 : ∀ q ∈ lpWires126_41, orbitChoiceValid tenOrbitShape126 lpAssume126_41 330 q := by
  intro q h
  exact orbitChoiceFast_sound tenOrbitShape126 lpAssume126_41 330 q (by decide +kernel) (lpOrbitOk126_41_fast _ h)

end UnionClosedBoundary.FiniteMask
