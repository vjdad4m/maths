import CardinalityNineOuterRepair53Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP53_0 : ShapeLPCombo 9 := [
  (11, .score 1), (22, .score 5), (22, .score 6), (22, .score 7), (22, .score 8),
  (900, .known 511), (800, .known 510), (611, .known 509), (533, .fixed 508 true)]

def nineOuterRepairCase53_0 : NineOuterCase nineOuterRepairShape53 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP53_0 (lpPass_from_nineFast nineOuterRepairShape53 (shapeKnown 9 nineOuterRepairShape53)
    (outerFixed nineOuterRepairShape53 508 none) nineOuterRepairLP53_0 nineOuterRepairMask53 nineOuterRepairMask53OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
