import CardinalityNineOuterRepair120Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP120_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (28, .score 4), (28, .score 6),
  (18, .score 7), (900, .known 511), (650, .known 510), (650, .known 509), (650, .known 507),
  (800, .known 503), (800, .known 479), (431, .fixed 127 true)]

def nineOuterRepairCase120_0 : NineOuterCase nineOuterRepairShape120 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP120_0 (lpPass_from_nineFast nineOuterRepairShape120 (shapeKnown 9 nineOuterRepairShape120)
    (outerFixed nineOuterRepairShape120 127 none) nineOuterRepairLP120_0 nineOuterRepairMask120 nineOuterRepairMask120OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP120_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (23, .score 4), (23, .score 6),
  (21, .score 7), (900, .known 511), (618, .known 510), (618, .known 509), (618, .known 507),
  (800, .known 503), (800, .known 479), (355, .fixed 415 true)]

def nineOuterRepairCase120_1 : NineOuterCase nineOuterRepairShape120 where
  d := 415
  a := none
  proof := .leaf nineOuterRepairLP120_1 (lpPass_from_nineFast nineOuterRepairShape120 (shapeKnown 9 nineOuterRepairShape120)
    (outerFixed nineOuterRepairShape120 415 none) nineOuterRepairLP120_1 nineOuterRepairMask120 nineOuterRepairMask120OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP120_2 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (27, .score 4), (27, .score 6),
  (18, .score 7), (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507),
  (800, .known 503), (800, .known 479), (700, .fixed 471 true)]

def nineOuterRepairCase120_2 : NineOuterCase nineOuterRepairShape120 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP120_2 (lpPass_from_nineFast nineOuterRepairShape120 (shapeKnown 9 nineOuterRepairShape120)
    (outerFixed nineOuterRepairShape120 471 none) nineOuterRepairLP120_2 nineOuterRepairMask120 nineOuterRepairMask120OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP120_3 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (28, .score 4), (28, .score 6),
  (18, .score 7), (900, .known 511), (650, .known 510), (650, .known 509), (650, .known 507),
  (800, .known 503), (800, .known 479), (567, .fixed 475 true)]

def nineOuterRepairCase120_3 : NineOuterCase nineOuterRepairShape120 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP120_3 (lpPass_from_nineFast nineOuterRepairShape120 (shapeKnown 9 nineOuterRepairShape120)
    (outerFixed nineOuterRepairShape120 475 none) nineOuterRepairLP120_3 nineOuterRepairMask120 nineOuterRepairMask120OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP120_4 : ShapeLPCombo 9 := [
  (9, .score 0), (8, .score 1), (8, .score 2), (28, .score 4), (28, .score 6),
  (18, .score 7), (900, .known 511), (641, .known 510), (658, .known 509), (658, .known 507),
  (800, .known 503), (800, .known 479), (450, .fixed 505 true)]

def nineOuterRepairCase120_4 : NineOuterCase nineOuterRepairShape120 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP120_4 (lpPass_from_nineFast nineOuterRepairShape120 (shapeKnown 9 nineOuterRepairShape120)
    (outerFixed nineOuterRepairShape120 505 none) nineOuterRepairLP120_4 nineOuterRepairMask120 nineOuterRepairMask120OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
