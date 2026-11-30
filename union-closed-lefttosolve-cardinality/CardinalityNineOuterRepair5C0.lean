import CardinalityNineOuterRepair5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP5_0 : ShapeLPCombo 9 := [
  (9, .score 2), (45, .score 3), (45, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (564, .fixed 505 true)]

def nineOuterRepairCase5_0 : NineOuterCase nineOuterRepairShape5 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP5_0 (lpPass_from_nineFast nineOuterRepairShape5 (shapeKnown 9 nineOuterRepairShape5)
    (outerFixed nineOuterRepairShape5 505 none) nineOuterRepairLP5_0 nineOuterRepairMask5 nineOuterRepairMask5OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP5_1 : ShapeLPCombo 9 := [
  (9, .score 2), (45, .score 3), (45, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase5_1 : NineOuterCase nineOuterRepairShape5 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP5_1 (lpPass_from_nineFast nineOuterRepairShape5 (shapeKnown 9 nineOuterRepairShape5)
    (outerFixed nineOuterRepairShape5 508 none) nineOuterRepairLP5_1 nineOuterRepairMask5 nineOuterRepairMask5OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
