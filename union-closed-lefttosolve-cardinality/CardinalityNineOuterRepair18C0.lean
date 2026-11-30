import CardinalityNineOuterRepair18Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP18_0 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase18_0 : NineOuterCase nineOuterRepairShape18 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP18_0 (lpPass_from_nineFast nineOuterRepairShape18 (shapeKnown 9 nineOuterRepairShape18)
    (outerFixed nineOuterRepairShape18 508 none) nineOuterRepairLP18_0 nineOuterRepairMask18 nineOuterRepairMask18OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
