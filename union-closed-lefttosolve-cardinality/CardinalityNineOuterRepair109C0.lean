import CardinalityNineOuterRepair109Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP109_0 : ShapeLPCombo 9 := [
  (4, .score 0), (4, .score 1), (4, .score 2), (42, .score 4), (45, .score 5),
  (900, .known 511), (729, .known 510), (729, .known 509), (729, .known 507), (800, .known 503),
  (71, .fixed 487 true)]

def nineOuterRepairCase109_0 : NineOuterCase nineOuterRepairShape109 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP109_0 (lpPass_from_nineFast nineOuterRepairShape109 (shapeKnown 9 nineOuterRepairShape109)
    (outerFixed nineOuterRepairShape109 487 none) nineOuterRepairLP109_0 nineOuterRepairMask109 nineOuterRepairMask109OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP109_1 : ShapeLPCombo 9 := [
  (55, .score 4), (45, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (800, .known 503), (118, .fixed 487 false), (700, .fixed 499 true)]

def nineOuterRepairCase109_1 : NineOuterCase nineOuterRepairShape109 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP109_1 (lpPass_from_nineFast nineOuterRepairShape109 (shapeKnown 9 nineOuterRepairShape109)
    (outerFixed nineOuterRepairShape109 499 none) nineOuterRepairLP109_1 nineOuterRepairMask109 nineOuterRepairMask109OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP109_2 : ShapeLPCombo 9 := [
  (55, .score 4), (45, .score 5), (900, .known 511), (800, .known 510), (800, .known 509),
  (800, .known 507), (800, .known 503), (118, .fixed 487 false), (700, .fixed 505 true)]

def nineOuterRepairCase109_2 : NineOuterCase nineOuterRepairShape109 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP109_2 (lpPass_from_nineFast nineOuterRepairShape109 (shapeKnown 9 nineOuterRepairShape109)
    (outerFixed nineOuterRepairShape109 505 none) nineOuterRepairLP109_2 nineOuterRepairMask109 nineOuterRepairMask109OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
