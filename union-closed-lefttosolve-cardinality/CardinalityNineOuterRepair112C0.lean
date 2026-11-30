import CardinalityNineOuterRepair112Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP112_0 : ShapeLPCombo 9 := [
  (2, .score 0), (28, .score 2), (28, .score 4), (15, .score 6), (15, .score 7),
  (13, .score 8), (900, .known 511), (764, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (502, .fixed 223 true)]

def nineOuterRepairCase112_0 : NineOuterCase nineOuterRepairShape112 where
  d := 223
  a := none
  proof := .leaf nineOuterRepairLP112_0 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 223 none) nineOuterRepairLP112_0 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP112_1 : ShapeLPCombo 9 := [
  (4, .score 0), (26, .score 2), (26, .score 4), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (737, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (700, .fixed 471 true)]

def nineOuterRepairCase112_1 : NineOuterCase nineOuterRepairShape112 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP112_1 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 471 none) nineOuterRepairLP112_1 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP112_2 : ShapeLPCombo 9 := [
  (2, .score 0), (27, .score 2), (29, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (773, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (676, .fixed 478 true)]

def nineOuterRepairCase112_2 : NineOuterCase nineOuterRepairShape112 where
  d := 478
  a := none
  proof := .leaf nineOuterRepairLP112_2 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 478 none) nineOuterRepairLP112_2 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP112_3 : ShapeLPCombo 9 := [
  (10, .score 0), (26, .score 2), (20, .score 4), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (407, .fixed 487 true)]

def nineOuterRepairCase112_3 : NineOuterCase nineOuterRepairShape112 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP112_3 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 487 none) nineOuterRepairLP112_3 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP112_4 : ShapeLPCombo 9 := [
  (4, .score 0), (26, .score 2), (26, .score 4), (15, .score 6), (15, .score 7),
  (15, .score 8), (900, .known 511), (737, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (700, .fixed 501 true)]

def nineOuterRepairCase112_4 : NineOuterCase nineOuterRepairShape112 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP112_4 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 501 none) nineOuterRepairLP112_4 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP112_5 : ShapeLPCombo 9 := [
  (2, .score 0), (27, .score 2), (29, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (773, .known 510), (800, .known 509), (800, .known 503),
  (800, .known 479), (676, .fixed 502 true)]

def nineOuterRepairCase112_5 : NineOuterCase nineOuterRepairShape112 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP112_5 (lpPass_from_nineFast nineOuterRepairShape112 (shapeKnown 9 nineOuterRepairShape112)
    (outerFixed nineOuterRepairShape112 502 none) nineOuterRepairLP112_5 nineOuterRepairMask112 nineOuterRepairMask112OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
