import CardinalityNineOuterRepair61Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP61_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (25, .score 3), (20, .score 4), (34, .score 8),
  (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507), (700, .fixed 319 true)]

def nineOuterRepairCase61_0 : NineOuterCase nineOuterRepairShape61 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP61_0 (lpPass_from_nineFast nineOuterRepairShape61 (shapeKnown 9 nineOuterRepairShape61)
    (outerFixed nineOuterRepairShape61 319 none) nineOuterRepairLP61_0 nineOuterRepairMask61 nineOuterRepairMask61OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP61_1 : ShapeLPCombo 9 := [
  (1, .score 0), (1, .score 1), (43, .score 3), (10, .score 4), (44, .score 8),
  (900, .known 511), (783, .known 510), (783, .known 509), (800, .known 507), (548, .fixed 463 true)]

def nineOuterRepairCase61_1 : NineOuterCase nineOuterRepairShape61 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP61_1 (lpPass_from_nineFast nineOuterRepairShape61 (shapeKnown 9 nineOuterRepairShape61)
    (outerFixed nineOuterRepairShape61 463 none) nineOuterRepairLP61_1 nineOuterRepairMask61 nineOuterRepairMask61OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP61_2 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (21, .score 3), (24, .score 4), (34, .score 8),
  (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507), (382, .fixed 499 true)]

def nineOuterRepairCase61_2 : NineOuterCase nineOuterRepairShape61 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP61_2 (lpPass_from_nineFast nineOuterRepairShape61 (shapeKnown 9 nineOuterRepairShape61)
    (outerFixed nineOuterRepairShape61 499 none) nineOuterRepairLP61_2 nineOuterRepairMask61 nineOuterRepairMask61OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP61_3 : ShapeLPCombo 9 := [
  (44, .score 3), (11, .score 4), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 505 true)]

def nineOuterRepairCase61_3 : NineOuterCase nineOuterRepairShape61 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP61_3 (lpPass_from_nineFast nineOuterRepairShape61 (shapeKnown 9 nineOuterRepairShape61)
    (outerFixed nineOuterRepairShape61 505 none) nineOuterRepairLP61_3 nineOuterRepairMask61 nineOuterRepairMask61OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP61_4 : ShapeLPCombo 9 := [
  (44, .score 3), (11, .score 4), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 507), (700, .fixed 508 true)]

def nineOuterRepairCase61_4 : NineOuterCase nineOuterRepairShape61 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP61_4 (lpPass_from_nineFast nineOuterRepairShape61 (shapeKnown 9 nineOuterRepairShape61)
    (outerFixed nineOuterRepairShape61 508 none) nineOuterRepairLP61_4 nineOuterRepairMask61 nineOuterRepairMask61OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
