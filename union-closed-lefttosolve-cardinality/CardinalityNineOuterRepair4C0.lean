import CardinalityNineOuterRepair4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP4_0 : ShapeLPCombo 9 := [
  (12, .score 2), (45, .score 5), (43, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 487 true)]

def nineOuterRepairCase4_0 : NineOuterCase nineOuterRepairShape4 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP4_0 (lpPass_from_nineFast nineOuterRepairShape4 (shapeKnown 9 nineOuterRepairShape4)
    (outerFixed nineOuterRepairShape4 487 none) nineOuterRepairLP4_0 nineOuterRepairMask4 nineOuterRepairMask4OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP4_1 : ShapeLPCombo 9 := [
  (10, .score 2), (45, .score 5), (44, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (548, .fixed 505 true)]

def nineOuterRepairCase4_1 : NineOuterCase nineOuterRepairShape4 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP4_1 (lpPass_from_nineFast nineOuterRepairShape4 (shapeKnown 9 nineOuterRepairShape4)
    (outerFixed nineOuterRepairShape4 505 none) nineOuterRepairLP4_1 nineOuterRepairMask4 nineOuterRepairMask4OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP4_2 : ShapeLPCombo 9 := [
  (12, .score 2), (45, .score 5), (43, .score 6), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase4_2 : NineOuterCase nineOuterRepairShape4 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP4_2 (lpPass_from_nineFast nineOuterRepairShape4 (shapeKnown 9 nineOuterRepairShape4)
    (outerFixed nineOuterRepairShape4 508 none) nineOuterRepairLP4_2 nineOuterRepairMask4 nineOuterRepairMask4OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
