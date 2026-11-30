import CardinalityNineOuterRepair46Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP46_0 : ShapeLPCombo 9 := [
  (29, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (14, .score 6),
  (15, .score 7), (900, .known 511), (800, .known 510), (800, .known 507), (474, .fixed 127 true)]

def nineOuterRepairCase46_0 : NineOuterCase nineOuterRepairShape46 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP46_0 (lpPass_from_nineFast nineOuterRepairShape46 (shapeKnown 9 nineOuterRepairShape46)
    (outerFixed nineOuterRepairShape46 127 none) nineOuterRepairLP46_0 nineOuterRepairMask46 nineOuterRepairMask46OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP46_1 : ShapeLPCombo 9 := [
  (29, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (12, .score 6),
  (16, .score 7), (900, .known 511), (800, .known 510), (800, .known 507), (513, .fixed 443 true)]

def nineOuterRepairCase46_1 : NineOuterCase nineOuterRepairShape46 where
  d := 443
  a := none
  proof := .leaf nineOuterRepairLP46_1 (lpPass_from_nineFast nineOuterRepairShape46 (shapeKnown 9 nineOuterRepairShape46)
    (outerFixed nineOuterRepairShape46 443 none) nineOuterRepairLP46_1 nineOuterRepairMask46 nineOuterRepairMask46OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP46_2 : ShapeLPCombo 9 := [
  (28, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (14, .score 6),
  (17, .score 7), (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase46_2 : NineOuterCase nineOuterRepairShape46 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP46_2 (lpPass_from_nineFast nineOuterRepairShape46 (shapeKnown 9 nineOuterRepairShape46)
    (outerFixed nineOuterRepairShape46 506 none) nineOuterRepairLP46_2 nineOuterRepairMask46 nineOuterRepairMask46OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP46_3 : ShapeLPCombo 9 := [
  (28, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (14, .score 6),
  (17, .score 7), (900, .known 511), (800, .known 510), (800, .known 507), (283, .fixed 508 true)]

def nineOuterRepairCase46_3 : NineOuterCase nineOuterRepairShape46 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP46_3 (lpPass_from_nineFast nineOuterRepairShape46 (shapeKnown 9 nineOuterRepairShape46)
    (outerFixed nineOuterRepairShape46 508 none) nineOuterRepairLP46_3 nineOuterRepairMask46 nineOuterRepairMask46OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
