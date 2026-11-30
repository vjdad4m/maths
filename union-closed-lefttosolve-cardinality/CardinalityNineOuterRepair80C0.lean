import CardinalityNineOuterRepair80Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP80_0 : ShapeLPCombo 9 := [
  (44, .score 2), (11, .score 4), (44, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (533, .fixed 487 true)]

def nineOuterRepairCase80_0 : NineOuterCase nineOuterRepairShape80 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP80_0 (lpPass_from_nineFast nineOuterRepairShape80 (shapeKnown 9 nineOuterRepairShape80)
    (outerFixed nineOuterRepairShape80 487 none) nineOuterRepairLP80_0 nineOuterRepairMask80 nineOuterRepairMask80OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP80_1 : ShapeLPCombo 9 := [
  (14, .score 2), (43, .score 4), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase80_1 : NineOuterCase nineOuterRepairShape80 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP80_1 (lpPass_from_nineFast nineOuterRepairShape80 (shapeKnown 9 nineOuterRepairShape80)
    (outerFixed nineOuterRepairShape80 501 none) nineOuterRepairLP80_1 nineOuterRepairMask80 nineOuterRepairMask80OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP80_2 : ShapeLPCombo 9 := [
  (43, .score 2), (14, .score 4), (43, .score 8), (900, .known 511), (800, .known 510),
  (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase80_2 : NineOuterCase nineOuterRepairShape80 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP80_2 (lpPass_from_nineFast nineOuterRepairShape80 (shapeKnown 9 nineOuterRepairShape80)
    (outerFixed nineOuterRepairShape80 502 none) nineOuterRepairLP80_2 nineOuterRepairMask80 nineOuterRepairMask80OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
