import CardinalityNineOuterRepair69Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP69_0 : ShapeLPCombo 9 := [
  (28, .score 1), (28, .score 3), (13, .score 5), (17, .score 6), (15, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (474, .fixed 127 true)]

def nineOuterRepairCase69_0 : NineOuterCase nineOuterRepairShape69 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP69_0 (lpPass_from_nineFast nineOuterRepairShape69 (shapeKnown 9 nineOuterRepairShape69)
    (outerFixed nineOuterRepairShape69 127 none) nineOuterRepairLP69_0 nineOuterRepairMask69 nineOuterRepairMask69OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP69_1 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (21, .score 5), (11, .score 6), (21, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (533, .fixed 431 true)]

def nineOuterRepairCase69_1 : NineOuterCase nineOuterRepairShape69 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP69_1 (lpPass_from_nineFast nineOuterRepairShape69 (shapeKnown 9 nineOuterRepairShape69)
    (outerFixed nineOuterRepairShape69 431 none) nineOuterRepairLP69_1 nineOuterRepairMask69 nineOuterRepairMask69OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP69_2 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (21, .score 5), (12, .score 6), (22, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase69_2 : NineOuterCase nineOuterRepairShape69 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP69_2 (lpPass_from_nineFast nineOuterRepairShape69 (shapeKnown 9 nineOuterRepairShape69)
    (outerFixed nineOuterRepairShape69 491 none) nineOuterRepairLP69_2 nineOuterRepairMask69 nineOuterRepairMask69OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP69_3 : ShapeLPCombo 9 := [
  (23, .score 1), (21, .score 3), (13, .score 5), (21, .score 6), (21, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (379, .fixed 499 true)]

def nineOuterRepairCase69_3 : NineOuterCase nineOuterRepairShape69 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP69_3 (lpPass_from_nineFast nineOuterRepairShape69 (shapeKnown 9 nineOuterRepairShape69)
    (outerFixed nineOuterRepairShape69 499 none) nineOuterRepairLP69_3 nineOuterRepairMask69 nineOuterRepairMask69OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP69_4 : ShapeLPCombo 9 := [
  (23, .score 1), (23, .score 3), (21, .score 5), (12, .score 6), (22, .score 7),
  (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 495), (700, .fixed 506 true)]

def nineOuterRepairCase69_4 : NineOuterCase nineOuterRepairShape69 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP69_4 (lpPass_from_nineFast nineOuterRepairShape69 (shapeKnown 9 nineOuterRepairShape69)
    (outerFixed nineOuterRepairShape69 506 none) nineOuterRepairLP69_4 nineOuterRepairMask69 nineOuterRepairMask69OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
