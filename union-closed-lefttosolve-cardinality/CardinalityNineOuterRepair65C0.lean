import CardinalityNineOuterRepair65Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP65_0 : ShapeLPCombo 9 := [
  (10, .score 0), (28, .score 2), (17, .score 4), (17, .score 5), (27, .score 6),
  (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503), (442, .fixed 471 true)]

def nineOuterRepairCase65_0 : NineOuterCase nineOuterRepairShape65 where
  d := 471
  a := none
  proof := .leaf nineOuterRepairLP65_0 (lpPass_from_nineFast nineOuterRepairShape65 (shapeKnown 9 nineOuterRepairShape65)
    (outerFixed nineOuterRepairShape65 471 none) nineOuterRepairLP65_0 nineOuterRepairMask65 nineOuterRepairMask65OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP65_1 : ShapeLPCombo 9 := [
  (10, .score 0), (28, .score 2), (18, .score 4), (18, .score 5), (27, .score 6),
  (900, .known 511), (628, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase65_1 : NineOuterCase nineOuterRepairShape65 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP65_1 (lpPass_from_nineFast nineOuterRepairShape65 (shapeKnown 9 nineOuterRepairShape65)
    (outerFixed nineOuterRepairShape65 501 none) nineOuterRepairLP65_1 nineOuterRepairMask65 nineOuterRepairMask65OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP65_2 : ShapeLPCombo 9 := [
  (23, .score 2), (23, .score 4), (23, .score 5), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 502 true)]

def nineOuterRepairCase65_2 : NineOuterCase nineOuterRepairShape65 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP65_2 (lpPass_from_nineFast nineOuterRepairShape65 (shapeKnown 9 nineOuterRepairShape65)
    (outerFixed nineOuterRepairShape65 502 none) nineOuterRepairLP65_2 nineOuterRepairMask65 nineOuterRepairMask65OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP65_3 : ShapeLPCombo 9 := [
  (23, .score 2), (23, .score 4), (23, .score 5), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (359, .fixed 505 true)]

def nineOuterRepairCase65_3 : NineOuterCase nineOuterRepairShape65 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP65_3 (lpPass_from_nineFast nineOuterRepairShape65 (shapeKnown 9 nineOuterRepairShape65)
    (outerFixed nineOuterRepairShape65 505 none) nineOuterRepairLP65_3 nineOuterRepairMask65 nineOuterRepairMask65OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP65_4 : ShapeLPCombo 9 := [
  (23, .score 2), (23, .score 4), (23, .score 5), (32, .score 6), (900, .known 511),
  (800, .known 510), (800, .known 509), (800, .known 503), (700, .fixed 508 true)]

def nineOuterRepairCase65_4 : NineOuterCase nineOuterRepairShape65 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP65_4 (lpPass_from_nineFast nineOuterRepairShape65 (shapeKnown 9 nineOuterRepairShape65)
    (outerFixed nineOuterRepairShape65 508 none) nineOuterRepairLP65_4 nineOuterRepairMask65 nineOuterRepairMask65OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
