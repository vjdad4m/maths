import CardinalityNineOuterRepair129Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP129_0 : ShapeLPCombo 9 := [
  (15, .score 0), (15, .score 1), (15, .score 2), (5, .score 3), (9, .score 4),
  (39, .score 5), (900, .known 511), (538, .known 510), (538, .known 509), (538, .known 507),
  (710, .known 503), (640, .known 495), (480, .fixed 487 true)]

def nineOuterRepairCase129_0 : NineOuterCase nineOuterRepairShape129 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP129_0 (lpPass_from_nineFast nineOuterRepairShape129 (shapeKnown 9 nineOuterRepairShape129)
    (outerFixed nineOuterRepairShape129 487 none) nineOuterRepairLP129_0 nineOuterRepairMask129 nineOuterRepairMask129OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
