import CardinalityNineOuterRepair14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP14_0 : ShapeLPCombo 9 := [
  (46, .score 4), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 499 true)]

def nineOuterRepairCase14_0 : NineOuterCase nineOuterRepairShape14 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP14_0 (lpPass_from_nineFast nineOuterRepairShape14 (shapeKnown 9 nineOuterRepairShape14)
    (outerFixed nineOuterRepairShape14 499 none) nineOuterRepairLP14_0 nineOuterRepairMask14 nineOuterRepairMask14OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP14_1 : ShapeLPCombo 9 := [
  (46, .score 4), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase14_1 : NineOuterCase nineOuterRepairShape14 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP14_1 (lpPass_from_nineFast nineOuterRepairShape14 (shapeKnown 9 nineOuterRepairShape14)
    (outerFixed nineOuterRepairShape14 508 none) nineOuterRepairLP14_1 nineOuterRepairMask14 nineOuterRepairMask14OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
