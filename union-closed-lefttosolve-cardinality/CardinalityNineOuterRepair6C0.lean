import CardinalityNineOuterRepair6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP6_0 : ShapeLPCombo 9 := [
  (1, .score 0), (22, .score 2), (22, .score 3), (21, .score 4), (33, .score 8),
  (900, .known 511), (783, .known 510), (800, .known 509), (700, .fixed 319 true)]

def nineOuterRepairCase6_0 : NineOuterCase nineOuterRepairShape6 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP6_0 (lpPass_from_nineFast nineOuterRepairShape6 (shapeKnown 9 nineOuterRepairShape6)
    (outerFixed nineOuterRepairShape6 319 none) nineOuterRepairLP6_0 nineOuterRepairMask6 nineOuterRepairMask6OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP6_1 : ShapeLPCombo 9 := [
  (1, .score 0), (22, .score 2), (22, .score 3), (21, .score 4), (34, .score 8),
  (900, .known 511), (783, .known 510), (800, .known 509), (390, .fixed 463 true)]

def nineOuterRepairCase6_1 : NineOuterCase nineOuterRepairShape6 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP6_1 (lpPass_from_nineFast nineOuterRepairShape6 (shapeKnown 9 nineOuterRepairShape6)
    (outerFixed nineOuterRepairShape6 463 none) nineOuterRepairLP6_1 nineOuterRepairMask6 nineOuterRepairMask6OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP6_2 : ShapeLPCombo 9 := [
  (2, .score 0), (22, .score 2), (19, .score 3), (24, .score 4), (34, .score 8),
  (900, .known 511), (773, .known 510), (800, .known 509), (410, .fixed 501 true)]

def nineOuterRepairCase6_2 : NineOuterCase nineOuterRepairShape6 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP6_2 (lpPass_from_nineFast nineOuterRepairShape6 (shapeKnown 9 nineOuterRepairShape6)
    (outerFixed nineOuterRepairShape6 501 none) nineOuterRepairLP6_2 nineOuterRepairMask6 nineOuterRepairMask6OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP6_3 : ShapeLPCombo 9 := [
  (22, .score 2), (22, .score 3), (22, .score 4), (33, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase6_3 : NineOuterCase nineOuterRepairShape6 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP6_3 (lpPass_from_nineFast nineOuterRepairShape6 (shapeKnown 9 nineOuterRepairShape6)
    (outerFixed nineOuterRepairShape6 508 none) nineOuterRepairLP6_3 nineOuterRepairMask6 nineOuterRepairMask6OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
