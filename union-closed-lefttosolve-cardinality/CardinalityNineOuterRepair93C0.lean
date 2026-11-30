import CardinalityNineOuterRepair93Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP93_0 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (8, .score 2), (22, .score 6), (22, .score 7),
  (22, .score 8), (900, .known 511), (584, .known 510), (584, .known 509), (665, .known 507),
  (390, .fixed 505 true)]

def nineOuterRepairCase93_0 : NineOuterCase nineOuterRepairShape93 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP93_0 (lpPass_from_nineFast nineOuterRepairShape93 (shapeKnown 9 nineOuterRepairShape93)
    (outerFixed nineOuterRepairShape93 505 none) nineOuterRepairLP93_0 nineOuterRepairMask93 nineOuterRepairMask93OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
