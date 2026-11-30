import CardinalityNineOuterRepair23Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP23_0 : ShapeLPCombo 9 := [
  (4, .score 0), (19, .score 2), (19, .score 3), (19, .score 4), (20, .score 7),
  (20, .score 8), (900, .known 511), (728, .known 510), (800, .known 509), (700, .fixed 415 true)]

def nineOuterRepairCase23_0 : NineOuterCase nineOuterRepairShape23 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP23_0 (lpPass_from_nineFast nineOuterRepairShape23 (shapeKnown 9 nineOuterRepairShape23)
    (outerFixed nineOuterRepairShape23 415 none) nineOuterRepairLP23_0 nineOuterRepairMask23 nineOuterRepairMask23OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP23_1 : ShapeLPCombo 9 := [
  (10, .score 0), (22, .score 2), (13, .score 3), (11, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (628, .known 510), (800, .known 509), (542, .fixed 493 true)]

def nineOuterRepairCase23_1 : NineOuterCase nineOuterRepairShape23 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP23_1 (lpPass_from_nineFast nineOuterRepairShape23 (shapeKnown 9 nineOuterRepairShape23)
    (outerFixed nineOuterRepairShape23 493 none) nineOuterRepairLP23_1 nineOuterRepairMask23 nineOuterRepairMask23OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP23_2 : ShapeLPCombo 9 := [
  (3, .score 0), (17, .score 2), (17, .score 3), (17, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (746, .known 510), (800, .known 509), (652, .fixed 508 true)]

def nineOuterRepairCase23_2 : NineOuterCase nineOuterRepairShape23 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP23_2 (lpPass_from_nineFast nineOuterRepairShape23 (shapeKnown 9 nineOuterRepairShape23)
    (outerFixed nineOuterRepairShape23 508 none) nineOuterRepairLP23_2 nineOuterRepairMask23 nineOuterRepairMask23OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
