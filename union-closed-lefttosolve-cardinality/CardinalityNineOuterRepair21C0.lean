import CardinalityNineOuterRepair21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP21_0 : ShapeLPCombo 9 := [
  (55, .score 2), (45, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 487 true), (118, .fixed 505 false)]

def nineOuterRepairCase21_0 : NineOuterCase nineOuterRepairShape21 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP21_0 (lpPass_from_nineFast nineOuterRepairShape21 (shapeKnown 9 nineOuterRepairShape21)
    (outerFixed nineOuterRepairShape21 487 none) nineOuterRepairLP21_0 nineOuterRepairMask21 nineOuterRepairMask21OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP21_1 : ShapeLPCombo 9 := [
  (8, .score 2), (46, .score 3), (45, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (574, .fixed 505 true)]

def nineOuterRepairCase21_1 : NineOuterCase nineOuterRepairShape21 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP21_1 (lpPass_from_nineFast nineOuterRepairShape21 (shapeKnown 9 nineOuterRepairShape21)
    (outerFixed nineOuterRepairShape21 505 none) nineOuterRepairLP21_1 nineOuterRepairMask21 nineOuterRepairMask21OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP21_2 : ShapeLPCombo 9 := [
  (10, .score 2), (45, .score 3), (44, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase21_2 : NineOuterCase nineOuterRepairShape21 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP21_2 (lpPass_from_nineFast nineOuterRepairShape21 (shapeKnown 9 nineOuterRepairShape21)
    (outerFixed nineOuterRepairShape21 508 none) nineOuterRepairLP21_2 nineOuterRepairMask21 nineOuterRepairMask21OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
