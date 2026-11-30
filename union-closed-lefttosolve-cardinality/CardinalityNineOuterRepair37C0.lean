import CardinalityNineOuterRepair37Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP37_0 : ShapeLPCombo 9 := [
  (43, .score 2), (3, .score 3), (40, .score 7), (14, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (661, .fixed 501 true)]

def nineOuterRepairCase37_0 : NineOuterCase nineOuterRepairShape37 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP37_0 (lpPass_from_nineFast nineOuterRepairShape37 (shapeKnown 9 nineOuterRepairShape37)
    (outerFixed nineOuterRepairShape37 501 none) nineOuterRepairLP37_0 nineOuterRepairMask37 nineOuterRepairMask37OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP37_1 : ShapeLPCombo 9 := [
  (16, .score 2), (30, .score 3), (27, .score 7), (27, .score 8), (900, .known 511),
  (800, .known 510), (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase37_1 : NineOuterCase nineOuterRepairShape37 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP37_1 (lpPass_from_nineFast nineOuterRepairShape37 (shapeKnown 9 nineOuterRepairShape37)
    (outerFixed nineOuterRepairShape37 508 none) nineOuterRepairLP37_1 nineOuterRepairMask37 nineOuterRepairMask37OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
