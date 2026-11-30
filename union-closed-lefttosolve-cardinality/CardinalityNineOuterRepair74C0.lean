import CardinalityNineOuterRepair74Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP74_0 : ShapeLPCombo 9 := [
  (10, .score 0), (1, .score 1), (22, .score 3), (22, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (628, .known 510), (783, .known 509), (800, .known 507),
  (700, .fixed 415 true)]

def nineOuterRepairCase74_0 : NineOuterCase nineOuterRepairShape74 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP74_0 (lpPass_from_nineFast nineOuterRepairShape74 (shapeKnown 9 nineOuterRepairShape74)
    (outerFixed nineOuterRepairShape74 415 none) nineOuterRepairLP74_0 nineOuterRepairMask74 nineOuterRepairMask74OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP74_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (22, .score 3), (13, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (625, .known 510), (625, .known 509), (800, .known 507),
  (507, .fixed 491 true)]

def nineOuterRepairCase74_1 : NineOuterCase nineOuterRepairShape74 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP74_1 (lpPass_from_nineFast nineOuterRepairShape74 (shapeKnown 9 nineOuterRepairShape74)
    (outerFixed nineOuterRepairShape74 491 none) nineOuterRepairLP74_1 nineOuterRepairMask74 nineOuterRepairMask74OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP74_2 : ShapeLPCombo 9 := [
  (11, .score 0), (22, .score 3), (22, .score 4), (22, .score 7), (22, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase74_2 : NineOuterCase nineOuterRepairShape74 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP74_2 (lpPass_from_nineFast nineOuterRepairShape74 (shapeKnown 9 nineOuterRepairShape74)
    (outerFixed nineOuterRepairShape74 505 none) nineOuterRepairLP74_2 nineOuterRepairMask74 nineOuterRepairMask74OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP74_3 : ShapeLPCombo 9 := [
  (10, .score 0), (1, .score 1), (22, .score 3), (22, .score 4), (22, .score 7),
  (22, .score 8), (900, .known 511), (628, .known 510), (783, .known 509), (800, .known 507),
  (533, .fixed 508 true)]

def nineOuterRepairCase74_3 : NineOuterCase nineOuterRepairShape74 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP74_3 (lpPass_from_nineFast nineOuterRepairShape74 (shapeKnown 9 nineOuterRepairShape74)
    (outerFixed nineOuterRepairShape74 508 none) nineOuterRepairLP74_3 nineOuterRepairMask74 nineOuterRepairMask74OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
