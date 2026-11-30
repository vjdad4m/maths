import CardinalityNineOuterRepair72Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP72_0 : ShapeLPCombo 9 := [
  (3, .score 0), (3, .score 1), (3, .score 2), (40, .score 3), (52, .score 8),
  (900, .known 511), (756, .known 510), (756, .known 509), (756, .known 507), (96, .fixed 487 true)]

def nineOuterRepairCase72_0 : NineOuterCase nineOuterRepairShape72 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP72_0 (lpPass_from_nineFast nineOuterRepairShape72 (shapeKnown 9 nineOuterRepairShape72)
    (outerFixed nineOuterRepairShape72 487 none) nineOuterRepairLP72_0 nineOuterRepairMask72 nineOuterRepairMask72OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP72_1 : ShapeLPCombo 9 := [
  (45, .score 3), (55, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase72_1 : NineOuterCase nineOuterRepairShape72 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP72_1 (lpPass_from_nineFast nineOuterRepairShape72 (shapeKnown 9 nineOuterRepairShape72)
    (outerFixed nineOuterRepairShape72 505 none) nineOuterRepairLP72_1 nineOuterRepairMask72 nineOuterRepairMask72OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
