import CardinalityNineOuterRepair16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP16_0 : ShapeLPCombo 9 := [
  (11, .score 4), (44, .score 5), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 499 true)]

def nineOuterRepairCase16_0 : NineOuterCase nineOuterRepairShape16 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP16_0 (lpPass_from_nineFast nineOuterRepairShape16 (shapeKnown 9 nineOuterRepairShape16)
    (outerFixed nineOuterRepairShape16 499 none) nineOuterRepairLP16_0 nineOuterRepairMask16 nineOuterRepairMask16OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP16_1 : ShapeLPCombo 9 := [
  (11, .score 4), (44, .score 5), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase16_1 : NineOuterCase nineOuterRepairShape16 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP16_1 (lpPass_from_nineFast nineOuterRepairShape16 (shapeKnown 9 nineOuterRepairShape16)
    (outerFixed nineOuterRepairShape16 508 none) nineOuterRepairLP16_1 nineOuterRepairMask16 nineOuterRepairMask16OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
