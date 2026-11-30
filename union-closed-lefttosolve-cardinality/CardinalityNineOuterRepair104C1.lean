import CardinalityNineOuterRepair104Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP104_6 : ShapeLPCombo 9 := [
  (33, .score 3), (23, .score 5), (23, .score 6), (22, .score 7), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 508 true)]

def nineOuterRepairCase104_6 : NineOuterCase nineOuterRepairShape104 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP104_6 (lpPass_from_nineFast nineOuterRepairShape104 (shapeKnown 9 nineOuterRepairShape104)
    (outerFixed nineOuterRepairShape104 508 none) nineOuterRepairLP104_6 nineOuterRepairMask104 nineOuterRepairMask104OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
