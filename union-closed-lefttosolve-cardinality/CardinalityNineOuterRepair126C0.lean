import CardinalityNineOuterRepair126Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP126_0 : ShapeLPCombo 9 := [
  (11, .score 0), (10, .score 1), (23, .score 3), (23, .score 5), (21, .score 7),
  (11, .score 8), (900, .known 511), (611, .known 510), (625, .known 509), (800, .known 507),
  (800, .known 495), (800, .known 447), (533, .fixed 191 true)]

def nineOuterRepairCase126_0 : NineOuterCase nineOuterRepairShape126 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP126_0 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 191 none) nineOuterRepairLP126_0 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP126_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (23, .score 3), (23, .score 5), (13, .score 7),
  (22, .score 8), (900, .known 511), (629, .known 510), (629, .known 509), (800, .known 507),
  (800, .known 495), (800, .known 447), (700, .fixed 431 true)]

def nineOuterRepairCase126_1 : NineOuterCase nineOuterRepairShape126 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP126_1 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 431 none) nineOuterRepairLP126_1 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP126_2 : ShapeLPCombo 9 := [
  (11, .score 0), (28, .score 3), (28, .score 5), (17, .score 7), (17, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 507), (800, .known 495),
  (800, .known 447), (700, .fixed 445 true)]

def nineOuterRepairCase126_2 : NineOuterCase nineOuterRepairShape126 where
  d := 445
  a := none
  proof := .leaf nineOuterRepairLP126_2 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 445 none) nineOuterRepairLP126_2 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP126_3 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (27, .score 3), (20, .score 5), (18, .score 7),
  (18, .score 8), (900, .known 511), (649, .known 510), (649, .known 509), (800, .known 507),
  (800, .known 495), (800, .known 447), (400, .fixed 463 true)]

def nineOuterRepairCase126_3 : NineOuterCase nineOuterRepairShape126 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP126_3 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 463 none) nineOuterRepairLP126_3 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP126_4 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (23, .score 3), (23, .score 5), (13, .score 7),
  (22, .score 8), (900, .known 511), (629, .known 510), (629, .known 509), (800, .known 507),
  (800, .known 495), (800, .known 447), (700, .fixed 491 true)]

def nineOuterRepairCase126_4 : NineOuterCase nineOuterRepairShape126 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP126_4 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 491 none) nineOuterRepairLP126_4 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP126_5 : ShapeLPCombo 9 := [
  (11, .score 0), (28, .score 3), (28, .score 5), (17, .score 7), (17, .score 8),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 507), (800, .known 495),
  (800, .known 447), (700, .fixed 493 true)]

def nineOuterRepairCase126_5 : NineOuterCase nineOuterRepairShape126 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP126_5 (lpPass_from_nineFast nineOuterRepairShape126 (shapeKnown 9 nineOuterRepairShape126)
    (outerFixed nineOuterRepairShape126 493 none) nineOuterRepairLP126_5 nineOuterRepairMask126 nineOuterRepairMask126OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
