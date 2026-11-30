import CardinalityTenOrbitCert222Data

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)

set_option maxHeartbeats 0
set_option maxRecDepth 55000

private theorem lpOrbitChunk222_1_0 : ∀ q ∈ lpWires222_1_0, orbitChoiceValid tenOrbitShape222 lpAssume222_1 13 q := by decide +kernel
theorem lpOrbitOk222_1 : ∀ q ∈ lpWires222_1, orbitChoiceValid tenOrbitShape222 lpAssume222_1 13 q := by
  intro q h
  exact lpOrbitChunk222_1_0 _ h

end UnionClosedBoundary.FiniteMask
