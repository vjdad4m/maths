import CardinalityNineOuterRepair43Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP43_0 : ShapeLPCombo 9 := [
  (43, .score 1), (13, .score 3), (14, .score 7), (30, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (510, .fixed 499 true)]

def nineOuterRepairCase43_0 : NineOuterCase nineOuterRepairShape43 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP43_0 (lpPass_from_nineFast nineOuterRepairShape43 (shapeKnown 9 nineOuterRepairShape43)
    (outerFixed nineOuterRepairShape43 499 none) nineOuterRepairLP43_0 nineOuterRepairMask43 nineOuterRepairMask43OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP43_1 : ShapeLPCombo 9 := [
  (29, .score 1), (29, .score 3), (14, .score 7), (29, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase43_1 : NineOuterCase nineOuterRepairShape43 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP43_1 (lpPass_from_nineFast nineOuterRepairShape43 (shapeKnown 9 nineOuterRepairShape43)
    (outerFixed nineOuterRepairShape43 506 none) nineOuterRepairLP43_1 nineOuterRepairMask43 nineOuterRepairMask43OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
