import CardinalityNineOuterRepair76Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP76_0 : ShapeLPCombo 9 := [
  (46, .score 3), (8, .score 4), (45, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (574, .fixed 491 true)]

def nineOuterRepairCase76_0 : NineOuterCase nineOuterRepairShape76 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP76_0 (lpPass_from_nineFast nineOuterRepairShape76 (shapeKnown 9 nineOuterRepairShape76)
    (outerFixed nineOuterRepairShape76 491 none) nineOuterRepairLP76_0 nineOuterRepairMask76 nineOuterRepairMask76OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP76_1 : ShapeLPCombo 9 := [
  (45, .score 3), (10, .score 4), (44, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase76_1 : NineOuterCase nineOuterRepairShape76 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP76_1 (lpPass_from_nineFast nineOuterRepairShape76 (shapeKnown 9 nineOuterRepairShape76)
    (outerFixed nineOuterRepairShape76 505 none) nineOuterRepairLP76_1 nineOuterRepairMask76 nineOuterRepairMask76OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP76_2 : ShapeLPCombo 9 := [
  (45, .score 3), (10, .score 4), (44, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase76_2 : NineOuterCase nineOuterRepairShape76 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP76_2 (lpPass_from_nineFast nineOuterRepairShape76 (shapeKnown 9 nineOuterRepairShape76)
    (outerFixed nineOuterRepairShape76 508 none) nineOuterRepairLP76_2 nineOuterRepairMask76 nineOuterRepairMask76OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
