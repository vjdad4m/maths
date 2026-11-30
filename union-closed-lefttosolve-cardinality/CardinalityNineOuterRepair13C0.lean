import CardinalityNineOuterRepair13Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP13_0 : ShapeLPCombo 9 := [
  (45, .score 4), (43, .score 7), (12, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 415 true)]

def nineOuterRepairCase13_0 : NineOuterCase nineOuterRepairShape13 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP13_0 (lpPass_from_nineFast nineOuterRepairShape13 (shapeKnown 9 nineOuterRepairShape13)
    (outerFixed nineOuterRepairShape13 415 none) nineOuterRepairLP13_0 nineOuterRepairMask13 nineOuterRepairMask13OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP13_1 : ShapeLPCombo 9 := [
  (45, .score 4), (12, .score 7), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 499 true)]

def nineOuterRepairCase13_1 : NineOuterCase nineOuterRepairShape13 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP13_1 (lpPass_from_nineFast nineOuterRepairShape13 (shapeKnown 9 nineOuterRepairShape13)
    (outerFixed nineOuterRepairShape13 499 none) nineOuterRepairLP13_1 nineOuterRepairMask13 nineOuterRepairMask13OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP13_2 : ShapeLPCombo 9 := [
  (45, .score 4), (43, .score 7), (12, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase13_2 : NineOuterCase nineOuterRepairShape13 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP13_2 (lpPass_from_nineFast nineOuterRepairShape13 (shapeKnown 9 nineOuterRepairShape13)
    (outerFixed nineOuterRepairShape13 508 none) nineOuterRepairLP13_2 nineOuterRepairMask13 nineOuterRepairMask13OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
