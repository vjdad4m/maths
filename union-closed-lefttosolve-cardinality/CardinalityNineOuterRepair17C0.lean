import CardinalityNineOuterRepair17Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP17_0 : ShapeLPCombo 9 := [
  (45, .score 2), (55, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase17_0 : NineOuterCase nineOuterRepairShape17 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP17_0 (lpPass_from_nineFast nineOuterRepairShape17 (shapeKnown 9 nineOuterRepairShape17)
    (outerFixed nineOuterRepairShape17 508 none) nineOuterRepairLP17_0 nineOuterRepairMask17 nineOuterRepairMask17OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
