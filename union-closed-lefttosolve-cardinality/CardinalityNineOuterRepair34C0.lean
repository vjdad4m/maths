import CardinalityNineOuterRepair34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP34_0 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 8), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase34_0 : NineOuterCase nineOuterRepairShape34 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP34_0 (lpPass_from_nineFast nineOuterRepairShape34 (shapeKnown 9 nineOuterRepairShape34)
    (outerFixed nineOuterRepairShape34 508 none) nineOuterRepairLP34_0 nineOuterRepairMask34 nineOuterRepairMask34OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
