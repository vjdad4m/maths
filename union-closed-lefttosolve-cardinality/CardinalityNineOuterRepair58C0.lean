import CardinalityNineOuterRepair58Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP58_0 : ShapeLPCombo 9 := [
  (1, .score 0), (9, .score 1), (1, .score 2), (44, .score 5), (44, .score 8),
  (900, .known 511), (783, .known 510), (645, .known 509), (783, .known 507), (700, .fixed 319 true)]

def nineOuterRepairCase58_0 : NineOuterCase nineOuterRepairShape58 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP58_0 (lpPass_from_nineFast nineOuterRepairShape58 (shapeKnown 9 nineOuterRepairShape58)
    (outerFixed nineOuterRepairShape58 319 none) nineOuterRepairLP58_0 nineOuterRepairMask58 nineOuterRepairMask58OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP58_1 : ShapeLPCombo 9 := [
  (9, .score 0), (45, .score 5), (45, .score 8), (900, .known 511), (645, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase58_1 : NineOuterCase nineOuterRepairShape58 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP58_1 (lpPass_from_nineFast nineOuterRepairShape58 (shapeKnown 9 nineOuterRepairShape58)
    (outerFixed nineOuterRepairShape58 505 none) nineOuterRepairLP58_1 nineOuterRepairMask58 nineOuterRepairMask58OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
