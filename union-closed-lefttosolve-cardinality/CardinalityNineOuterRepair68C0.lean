import CardinalityNineOuterRepair68Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP68_0 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (18, .score 5), (27, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 507), (800, .known 495), (435, .fixed 463 true)]

def nineOuterRepairCase68_0 : NineOuterCase nineOuterRepairShape68 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP68_0 (lpPass_from_nineFast nineOuterRepairShape68 (shapeKnown 9 nineOuterRepairShape68)
    (outerFixed nineOuterRepairShape68 463 none) nineOuterRepairLP68_0 nineOuterRepairMask68 nineOuterRepairMask68OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP68_1 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (23, .score 5), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 507), (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase68_1 : NineOuterCase nineOuterRepairShape68 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP68_1 (lpPass_from_nineFast nineOuterRepairShape68 (shapeKnown 9 nineOuterRepairShape68)
    (outerFixed nineOuterRepairShape68 491 none) nineOuterRepairLP68_1 nineOuterRepairMask68 nineOuterRepairMask68OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
