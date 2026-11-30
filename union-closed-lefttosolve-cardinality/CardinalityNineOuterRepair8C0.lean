import CardinalityNineOuterRepair8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP8_0 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (17, .score 4), (28, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 319 true)]

def nineOuterRepairCase8_0 : NineOuterCase nineOuterRepairShape8 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP8_0 (lpPass_from_nineFast nineOuterRepairShape8 (shapeKnown 9 nineOuterRepairShape8)
    (outerFixed nineOuterRepairShape8 319 none) nineOuterRepairLP8_0 nineOuterRepairMask8 nineOuterRepairMask8OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP8_1 : ShapeLPCombo 9 := [
  (29, .score 1), (29, .score 3), (14, .score 4), (29, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (486, .fixed 463 true)]

def nineOuterRepairCase8_1 : NineOuterCase nineOuterRepairShape8 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP8_1 (lpPass_from_nineFast nineOuterRepairShape8 (shapeKnown 9 nineOuterRepairShape8)
    (outerFixed nineOuterRepairShape8 463 none) nineOuterRepairLP8_1 nineOuterRepairMask8 nineOuterRepairMask8OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP8_2 : ShapeLPCombo 9 := [
  (24, .score 1), (21, .score 3), (21, .score 4), (33, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (379, .fixed 499 true)]

def nineOuterRepairCase8_2 : NineOuterCase nineOuterRepairShape8 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP8_2 (lpPass_from_nineFast nineOuterRepairShape8 (shapeKnown 9 nineOuterRepairShape8)
    (outerFixed nineOuterRepairShape8 499 none) nineOuterRepairLP8_2 nineOuterRepairMask8 nineOuterRepairMask8OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP8_3 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (17, .score 4), (28, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase8_3 : NineOuterCase nineOuterRepairShape8 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP8_3 (lpPass_from_nineFast nineOuterRepairShape8 (shapeKnown 9 nineOuterRepairShape8)
    (outerFixed nineOuterRepairShape8 506 none) nineOuterRepairLP8_3 nineOuterRepairMask8 nineOuterRepairMask8OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
