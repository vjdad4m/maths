import CardinalityNineOuterRepair29Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP29_0 : ShapeLPCombo 9 := [
  (29, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (29, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 319 true)]

def nineOuterRepairCase29_0 : NineOuterCase nineOuterRepairShape29 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP29_0 (lpPass_from_nineFast nineOuterRepairShape29 (shapeKnown 9 nineOuterRepairShape29)
    (outerFixed nineOuterRepairShape29 319 none) nineOuterRepairLP29_0 nineOuterRepairMask29 nineOuterRepairMask29OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP29_1 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (13, .score 5), (29, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (510, .fixed 475 true)]

def nineOuterRepairCase29_1 : NineOuterCase nineOuterRepairShape29 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP29_1 (lpPass_from_nineFast nineOuterRepairShape29 (shapeKnown 9 nineOuterRepairShape29)
    (outerFixed nineOuterRepairShape29 475 none) nineOuterRepairLP29_1 nineOuterRepairMask29 nineOuterRepairMask29OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP29_2 : ShapeLPCombo 9 := [
  (29, .score 1), (14, .score 3), (14, .score 4), (14, .score 5), (29, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase29_2 : NineOuterCase nineOuterRepairShape29 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP29_2 (lpPass_from_nineFast nineOuterRepairShape29 (shapeKnown 9 nineOuterRepairShape29)
    (outerFixed nineOuterRepairShape29 506 none) nineOuterRepairLP29_2 nineOuterRepairMask29 nineOuterRepairMask29OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP29_3 : ShapeLPCombo 9 := [
  (25, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (29, .score 8),
  (900, .known 511), (800, .known 510), (800, .known 507), (321, .fixed 508 true)]

def nineOuterRepairCase29_3 : NineOuterCase nineOuterRepairShape29 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP29_3 (lpPass_from_nineFast nineOuterRepairShape29 (shapeKnown 9 nineOuterRepairShape29)
    (outerFixed nineOuterRepairShape29 508 none) nineOuterRepairLP29_3 nineOuterRepairMask29 nineOuterRepairMask29OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
