import CardinalityNineOuterRepair10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP10_0 : ShapeLPCombo 9 := [
  (23, .score 1), (22, .score 3), (22, .score 4), (22, .score 5), (10, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (548, .fixed 127 true)]

def nineOuterRepairCase10_0 : NineOuterCase nineOuterRepairShape10 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP10_0 (lpPass_from_nineFast nineOuterRepairShape10 (shapeKnown 9 nineOuterRepairShape10)
    (outerFixed nineOuterRepairShape10 127 none) nineOuterRepairLP10_0 nineOuterRepairMask10 nineOuterRepairMask10OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP10_1 : ShapeLPCombo 9 := [
  (23, .score 1), (22, .score 3), (10, .score 4), (22, .score 5), (22, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (548, .fixed 491 true)]

def nineOuterRepairCase10_1 : NineOuterCase nineOuterRepairShape10 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP10_1 (lpPass_from_nineFast nineOuterRepairShape10 (shapeKnown 9 nineOuterRepairShape10)
    (outerFixed nineOuterRepairShape10 491 none) nineOuterRepairLP10_1 nineOuterRepairMask10 nineOuterRepairMask10OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP10_2 : ShapeLPCombo 9 := [
  (23, .score 1), (22, .score 3), (12, .score 4), (21, .score 5), (21, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase10_2 : NineOuterCase nineOuterRepairShape10 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP10_2 (lpPass_from_nineFast nineOuterRepairShape10 (shapeKnown 9 nineOuterRepairShape10)
    (outerFixed nineOuterRepairShape10 506 none) nineOuterRepairLP10_2 nineOuterRepairMask10 nineOuterRepairMask10OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP10_3 : ShapeLPCombo 9 := [
  (22, .score 1), (11, .score 3), (22, .score 4), (22, .score 5), (22, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (367, .fixed 508 true)]

def nineOuterRepairCase10_3 : NineOuterCase nineOuterRepairShape10 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP10_3 (lpPass_from_nineFast nineOuterRepairShape10 (shapeKnown 9 nineOuterRepairShape10)
    (outerFixed nineOuterRepairShape10 508 none) nineOuterRepairLP10_3 nineOuterRepairMask10 nineOuterRepairMask10OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
