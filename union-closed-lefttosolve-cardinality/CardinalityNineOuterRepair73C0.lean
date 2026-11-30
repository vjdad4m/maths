import CardinalityNineOuterRepair73Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP73_0 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (8, .fixed 487 true)]

def nineOuterRepairCase73_0 : NineOuterCase nineOuterRepairShape73 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP73_0 (lpPass_from_nineFast nineOuterRepairShape73 (shapeKnown 9 nineOuterRepairShape73)
    (outerFixed nineOuterRepairShape73 487 none) nineOuterRepairLP73_0 nineOuterRepairMask73 nineOuterRepairMask73OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP73_1 : ShapeLPCombo 9 := [
  (46, .score 3), (54, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase73_1 : NineOuterCase nineOuterRepairShape73 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP73_1 (lpPass_from_nineFast nineOuterRepairShape73 (shapeKnown 9 nineOuterRepairShape73)
    (outerFixed nineOuterRepairShape73 505 none) nineOuterRepairLP73_1 nineOuterRepairMask73 nineOuterRepairMask73OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
