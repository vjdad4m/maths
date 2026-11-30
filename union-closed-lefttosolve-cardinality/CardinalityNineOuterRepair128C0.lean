import CardinalityNineOuterRepair128Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP128_0 : ShapeLPCombo 9 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (9, .score 3), (5, .score 4),
  (39, .score 8), (900, .known 511), (538, .known 510), (538, .known 509), (538, .known 507),
  (640, .known 503), (710, .known 495), (480, .fixed 487 true)]

def nineOuterRepairCase128_0 : NineOuterCase nineOuterRepairShape128 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP128_0 (lpPass_from_nineFast nineOuterRepairShape128 (shapeKnown 9 nineOuterRepairShape128)
    (outerFixed nineOuterRepairShape128 487 none) nineOuterRepairLP128_0 nineOuterRepairMask128 nineOuterRepairMask128OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
