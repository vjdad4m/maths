import CardinalityNineOuterRepair39Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP39_0 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 501 true)]

def nineOuterRepairCase39_0 : NineOuterCase nineOuterRepairShape39 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP39_0 (lpPass_from_nineFast nineOuterRepairShape39 (shapeKnown 9 nineOuterRepairShape39)
    (outerFixed nineOuterRepairShape39 501 none) nineOuterRepairLP39_0 nineOuterRepairMask39 nineOuterRepairMask39OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP39_1 : ShapeLPCombo 9 := [
  (46, .score 2), (54, .score 4), (900, .known 511), (800, .known 510), (800, .known 509),
  (700, .fixed 508 true)]

def nineOuterRepairCase39_1 : NineOuterCase nineOuterRepairShape39 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP39_1 (lpPass_from_nineFast nineOuterRepairShape39 (shapeKnown 9 nineOuterRepairShape39)
    (outerFixed nineOuterRepairShape39 508 none) nineOuterRepairLP39_1 nineOuterRepairMask39 nineOuterRepairMask39OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
