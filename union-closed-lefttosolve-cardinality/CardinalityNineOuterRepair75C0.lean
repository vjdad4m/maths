import CardinalityNineOuterRepair75Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP75_0 : ShapeLPCombo 9 := [
  (3, .score 0), (3, .score 1), (40, .score 3), (9, .score 4), (45, .score 8),
  (900, .known 511), (756, .known 510), (756, .known 509), (800, .known 507), (564, .fixed 491 true)]

def nineOuterRepairCase75_0 : NineOuterCase nineOuterRepairShape75 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP75_0 (lpPass_from_nineFast nineOuterRepairShape75 (shapeKnown 9 nineOuterRepairShape75)
    (outerFixed nineOuterRepairShape75 491 none) nineOuterRepairLP75_0 nineOuterRepairMask75 nineOuterRepairMask75OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP75_1 : ShapeLPCombo 9 := [
  (13, .score 3), (43, .score 4), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase75_1 : NineOuterCase nineOuterRepairShape75 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP75_1 (lpPass_from_nineFast nineOuterRepairShape75 (shapeKnown 9 nineOuterRepairShape75)
    (outerFixed nineOuterRepairShape75 505 none) nineOuterRepairLP75_1 nineOuterRepairMask75 nineOuterRepairMask75OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP75_2 : ShapeLPCombo 9 := [
  (13, .score 3), (43, .score 4), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase75_2 : NineOuterCase nineOuterRepairShape75 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP75_2 (lpPass_from_nineFast nineOuterRepairShape75 (shapeKnown 9 nineOuterRepairShape75)
    (outerFixed nineOuterRepairShape75 508 none) nineOuterRepairLP75_2 nineOuterRepairMask75 nineOuterRepairMask75OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
