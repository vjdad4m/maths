import CardinalityNineOuterRepair78Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP78_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (14, .score 3), (21, .score 4), (10, .score 5),
  (34, .score 6), (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507),
  (548, .fixed 475 true)]

def nineOuterRepairCase78_0 : NineOuterCase nineOuterRepairShape78 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP78_0 (lpPass_from_nineFast nineOuterRepairShape78 (shapeKnown 9 nineOuterRepairShape78)
    (outerFixed nineOuterRepairShape78 475 none) nineOuterRepairLP78_0 nineOuterRepairMask78 nineOuterRepairMask78OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP78_1 : ShapeLPCombo 9 := [
  (7, .score 0), (19, .score 3), (19, .score 4), (19, .score 5), (35, .score 6),
  (900, .known 511), (675, .known 510), (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase78_1 : NineOuterCase nineOuterRepairShape78 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP78_1 (lpPass_from_nineFast nineOuterRepairShape78 (shapeKnown 9 nineOuterRepairShape78)
    (outerFixed nineOuterRepairShape78 505 none) nineOuterRepairLP78_1 nineOuterRepairMask78 nineOuterRepairMask78OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP78_2 : ShapeLPCombo 9 := [
  (22, .score 3), (22, .score 4), (22, .score 5), (33, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase78_2 : NineOuterCase nineOuterRepairShape78 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP78_2 (lpPass_from_nineFast nineOuterRepairShape78 (shapeKnown 9 nineOuterRepairShape78)
    (outerFixed nineOuterRepairShape78 508 none) nineOuterRepairLP78_2 nineOuterRepairMask78 nineOuterRepairMask78OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
