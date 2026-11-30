import CardinalityNineOuterRepair30Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP30_0 : ShapeLPCombo 9 := [
  (28, .score 1), (17, .score 3), (17, .score 4), (10, .score 5), (27, .score 6),
  (900, .known 511), (800, .known 510), (800, .known 507), (548, .fixed 475 true)]

def nineOuterRepairCase30_0 : NineOuterCase nineOuterRepairShape30 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP30_0 (lpPass_from_nineFast nineOuterRepairShape30 (shapeKnown 9 nineOuterRepairShape30)
    (outerFixed nineOuterRepairShape30 475 none) nineOuterRepairLP30_0 nineOuterRepairMask30 nineOuterRepairMask30OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP30_1 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (28, .score 6),
  (900, .known 511), (800, .known 510), (800, .known 507), (700, .fixed 506 true)]

def nineOuterRepairCase30_1 : NineOuterCase nineOuterRepairShape30 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP30_1 (lpPass_from_nineFast nineOuterRepairShape30 (shapeKnown 9 nineOuterRepairShape30)
    (outerFixed nineOuterRepairShape30 506 none) nineOuterRepairLP30_1 nineOuterRepairMask30 nineOuterRepairMask30OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP30_2 : ShapeLPCombo 9 := [
  (25, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (29, .score 6),
  (900, .known 511), (800, .known 510), (800, .known 507), (321, .fixed 508 true)]

def nineOuterRepairCase30_2 : NineOuterCase nineOuterRepairShape30 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP30_2 (lpPass_from_nineFast nineOuterRepairShape30 (shapeKnown 9 nineOuterRepairShape30)
    (outerFixed nineOuterRepairShape30 508 none) nineOuterRepairLP30_2 nineOuterRepairMask30 nineOuterRepairMask30OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
