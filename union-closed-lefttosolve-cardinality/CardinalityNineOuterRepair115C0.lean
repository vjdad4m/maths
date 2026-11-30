import CardinalityNineOuterRepair115Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP115_0 : ShapeLPCombo 9 := [
  (3, .score 0), (43, .score 1), (55, .score 8), (900, .known 511), (756, .known 510),
  (71, .known 509), (800, .known 507), (800, .known 503), (700, .fixed 499 true)]

def nineOuterRepairCase115_0 : NineOuterCase nineOuterRepairShape115 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP115_0 (lpPass_from_nineFast nineOuterRepairShape115 (shapeKnown 9 nineOuterRepairShape115)
    (outerFixed nineOuterRepairShape115 499 none) nineOuterRepairLP115_0 nineOuterRepairMask115 nineOuterRepairMask115OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
