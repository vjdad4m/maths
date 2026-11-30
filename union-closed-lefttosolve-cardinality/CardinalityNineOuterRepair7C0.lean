import CardinalityNineOuterRepair7Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP7_0 : ShapeLPCombo 9 := [
  (23, .score 2), (23, .score 3), (21, .score 4), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (379, .fixed 463 true)]

def nineOuterRepairCase7_0 : NineOuterCase nineOuterRepairShape7 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP7_0 (lpPass_from_nineFast nineOuterRepairShape7 (shapeKnown 9 nineOuterRepairShape7)
    (outerFixed nineOuterRepairShape7 463 none) nineOuterRepairLP7_0 nineOuterRepairMask7 nineOuterRepairMask7OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP7_1 : ShapeLPCombo 9 := [
  (23, .score 2), (22, .score 3), (22, .score 4), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (367, .fixed 501 true)]

def nineOuterRepairCase7_1 : NineOuterCase nineOuterRepairShape7 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP7_1 (lpPass_from_nineFast nineOuterRepairShape7 (shapeKnown 9 nineOuterRepairShape7)
    (outerFixed nineOuterRepairShape7 501 none) nineOuterRepairLP7_1 nineOuterRepairMask7 nineOuterRepairMask7OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP7_2 : ShapeLPCombo 9 := [
  (23, .score 2), (23, .score 3), (22, .score 4), (31, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase7_2 : NineOuterCase nineOuterRepairShape7 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP7_2 (lpPass_from_nineFast nineOuterRepairShape7 (shapeKnown 9 nineOuterRepairShape7)
    (outerFixed nineOuterRepairShape7 508 none) nineOuterRepairLP7_2 nineOuterRepairMask7 nineOuterRepairMask7OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
