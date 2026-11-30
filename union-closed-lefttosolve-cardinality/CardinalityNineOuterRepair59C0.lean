import CardinalityNineOuterRepair59Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP59_0 : ShapeLPCombo 9 := [
  (55, .score 5), (45, .score 6), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 487 true)]

def nineOuterRepairCase59_0 : NineOuterCase nineOuterRepairShape59 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP59_0 (lpPass_from_nineFast nineOuterRepairShape59 (shapeKnown 9 nineOuterRepairShape59)
    (outerFixed nineOuterRepairShape59 487 none) nineOuterRepairLP59_0 nineOuterRepairMask59 nineOuterRepairMask59OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP59_1 : ShapeLPCombo 9 := [
  (55, .score 5), (45, .score 6), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase59_1 : NineOuterCase nineOuterRepairShape59 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP59_1 (lpPass_from_nineFast nineOuterRepairShape59 (shapeKnown 9 nineOuterRepairShape59)
    (outerFixed nineOuterRepairShape59 505 none) nineOuterRepairLP59_1 nineOuterRepairMask59 nineOuterRepairMask59OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
