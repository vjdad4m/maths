import CardinalityNineOuterRepair126Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP126_6 : ShapeLPCombo 9 := [
  (6, .score 0), (6, .score 1), (26, .score 3), (26, .score 5), (19, .score 7),
  (19, .score 8), (900, .known 511), (706, .known 510), (706, .known 509), (800, .known 507),
  (800, .known 495), (800, .known 447), (533, .fixed 508 true)]

def nineOuterRepairCase126_6 : NineOuterCase nineOuterRepairShape126 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP126_6 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 508 none) nineOuterRepairLP126_6 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
