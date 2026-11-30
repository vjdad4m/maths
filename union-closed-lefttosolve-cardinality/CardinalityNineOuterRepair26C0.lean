import CardinalityNineOuterRepair26Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP26_0 : ShapeLPCombo 9 := [
  (24, .score 1), (19, .score 3), (19, .score 4), (19, .score 7), (19, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 415 true)]

def nineOuterRepairCase26_0 : NineOuterCase nineOuterRepairShape26 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP26_0 (lpPass_from_nineFast nineOuterRepairShape26 (shapeKnown 9 nineOuterRepairShape26)
    (outerFixed nineOuterRepairShape26 415 none) nineOuterRepairLP26_0 nineOuterRepairMask26 nineOuterRepairMask26OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP26_1 : ShapeLPCombo 9 := [
  (23, .score 1), (21, .score 3), (13, .score 4), (21, .score 7), (21, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (510, .fixed 491 true)]

def nineOuterRepairCase26_1 : NineOuterCase nineOuterRepairShape26 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP26_1 (lpPass_from_nineFast nineOuterRepairShape26 (shapeKnown 9 nineOuterRepairShape26)
    (outerFixed nineOuterRepairShape26 491 none) nineOuterRepairLP26_1 nineOuterRepairMask26 nineOuterRepairMask26OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP26_2 : ShapeLPCombo 9 := [
  (24, .score 1), (19, .score 3), (19, .score 4), (19, .score 7), (19, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase26_2 : NineOuterCase nineOuterRepairShape26 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP26_2 (lpPass_from_nineFast nineOuterRepairShape26 (shapeKnown 9 nineOuterRepairShape26)
    (outerFixed nineOuterRepairShape26 506 none) nineOuterRepairLP26_2 nineOuterRepairMask26 nineOuterRepairMask26OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP26_3 : ShapeLPCombo 9 := [
  (14, .score 1), (21, .score 3), (21, .score 4), (21, .score 7), (21, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (486, .fixed 508 true)]

def nineOuterRepairCase26_3 : NineOuterCase nineOuterRepairShape26 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP26_3 (lpPass_from_nineFast nineOuterRepairShape26 (shapeKnown 9 nineOuterRepairShape26)
    (outerFixed nineOuterRepairShape26 508 none) nineOuterRepairLP26_3 nineOuterRepairMask26 nineOuterRepairMask26OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
