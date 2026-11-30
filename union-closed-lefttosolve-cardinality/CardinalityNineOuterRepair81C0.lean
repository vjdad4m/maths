import CardinalityNineOuterRepair81Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP81_0 : ShapeLPCombo 9 := [
  (46, .score 2), (9, .score 4), (44, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (559, .fixed 487 true)]

def nineOuterRepairCase81_0 : NineOuterCase nineOuterRepairShape81 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP81_0 (lpPass_from_nineFast nineOuterRepairShape81 (shapeKnown 9 nineOuterRepairShape81)
    (outerFixed nineOuterRepairShape81 487 none) nineOuterRepairLP81_0 nineOuterRepairMask81 nineOuterRepairMask81OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP81_1 : ShapeLPCombo 9 := [
  (45, .score 2), (12, .score 4), (43, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase81_1 : NineOuterCase nineOuterRepairShape81 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP81_1 (lpPass_from_nineFast nineOuterRepairShape81 (shapeKnown 9 nineOuterRepairShape81)
    (outerFixed nineOuterRepairShape81 501 none) nineOuterRepairLP81_1 nineOuterRepairMask81 nineOuterRepairMask81OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP81_2 : ShapeLPCombo 9 := [
  (45, .score 2), (12, .score 4), (43, .score 5), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase81_2 : NineOuterCase nineOuterRepairShape81 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP81_2 (lpPass_from_nineFast nineOuterRepairShape81 (shapeKnown 9 nineOuterRepairShape81)
    (outerFixed nineOuterRepairShape81 502 none) nineOuterRepairLP81_2 nineOuterRepairMask81 nineOuterRepairMask81OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
