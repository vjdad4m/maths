import CardinalityNineOuterRepair45Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP45_0 : ShapeLPCombo 9 := [
  (46, .score 1), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 507),
  (700, .fixed 499 true)]

def nineOuterRepairCase45_0 : NineOuterCase nineOuterRepairShape45 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP45_0 (lpPass_from_nineFast nineOuterRepairShape45 (shapeKnown 9 nineOuterRepairShape45)
    (outerFixed nineOuterRepairShape45 499 none) nineOuterRepairLP45_0 nineOuterRepairMask45 nineOuterRepairMask45OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
