import CardinalityNineOuterRepair114Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP114_0 : ShapeLPCombo 9 := [
  (17, .score 0), (17, .score 1), (3, .score 2), (9, .score 3), (27, .score 7),
  (27, .score 8), (900, .known 511), (508, .known 510), (508, .known 509), (756, .known 507),
  (655, .known 503), (533, .fixed 499 true)]

def nineOuterRepairCase114_0 : NineOuterCase nineOuterRepairShape114 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP114_0 (lpPass_from_nineFast nineOuterRepairShape114 (shapeKnown 9 nineOuterRepairShape114)
    (outerFixed nineOuterRepairShape114 499 none) nineOuterRepairLP114_0 nineOuterRepairMask114 nineOuterRepairMask114OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
