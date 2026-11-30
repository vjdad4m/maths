import CardinalityNineOuterRepair67Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP67_0 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (23, .score 5), (32, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (800, .known 495), (700, .fixed 319 true)]

def nineOuterRepairCase67_0 : NineOuterCase nineOuterRepairShape67 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP67_0 (lpPass_from_nineFast nineOuterRepairShape67 (shapeKnown 9 nineOuterRepairShape67)
    (outerFixed nineOuterRepairShape67 319 none) nineOuterRepairLP67_0 nineOuterRepairMask67 nineOuterRepairMask67OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP67_1 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (17, .score 5), (28, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (800, .known 495), (450, .fixed 463 true)]

def nineOuterRepairCase67_1 : NineOuterCase nineOuterRepairShape67 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP67_1 (lpPass_from_nineFast nineOuterRepairShape67 (shapeKnown 9 nineOuterRepairShape67)
    (outerFixed nineOuterRepairShape67 463 none) nineOuterRepairLP67_1 nineOuterRepairMask67 nineOuterRepairMask67OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP67_2 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (23, .score 5), (32, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase67_2 : NineOuterCase nineOuterRepairShape67 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP67_2 (lpPass_from_nineFast nineOuterRepairShape67 (shapeKnown 9 nineOuterRepairShape67)
    (outerFixed nineOuterRepairShape67 491 none) nineOuterRepairLP67_2 nineOuterRepairMask67 nineOuterRepairMask67OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
