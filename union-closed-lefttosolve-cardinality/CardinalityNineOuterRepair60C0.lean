import CardinalityNineOuterRepair60Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP60_0 : ShapeLPCombo 9 := [
  (54, .score 3), (46, .score 6), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase60_0 : NineOuterCase nineOuterRepairShape60 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP60_0 (lpPass_from_nineFast nineOuterRepairShape60 (shapeKnown 9 nineOuterRepairShape60)
    (outerFixed nineOuterRepairShape60 505 none) nineOuterRepairLP60_0 nineOuterRepairMask60 nineOuterRepairMask60OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
