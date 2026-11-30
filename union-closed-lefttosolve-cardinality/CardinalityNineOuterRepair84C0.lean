import CardinalityNineOuterRepair84Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP84_0 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (494, .fixed 223 true)]

def nineOuterRepairCase84_0 : NineOuterCase nineOuterRepairShape84 where
  d := 223
  a := none
  proof := .leaf nineOuterRepairLP84_0 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 223 none) nineOuterRepairLP84_0 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP84_1 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (700, .fixed 475 true)]

def nineOuterRepairCase84_1 : NineOuterCase nineOuterRepairShape84 where
  d := 475
  a := none
  proof := .leaf nineOuterRepairLP84_1 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 475 none) nineOuterRepairLP84_1 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP84_2 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (700, .fixed 478 true)]

def nineOuterRepairCase84_2 : NineOuterCase nineOuterRepairShape84 where
  d := 478
  a := none
  proof := .leaf nineOuterRepairLP84_2 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 478 none) nineOuterRepairLP84_2 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP84_3 : ShapeLPCombo 9 := [
  (27, .score 1), (16, .score 3), (14, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (486, .fixed 491 true)]

def nineOuterRepairCase84_3 : NineOuterCase nineOuterRepairShape84 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP84_3 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 491 none) nineOuterRepairLP84_3 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP84_4 : ShapeLPCombo 9 := [
  (28, .score 1), (15, .score 3), (15, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (700, .fixed 506 true)]

def nineOuterRepairCase84_4 : NineOuterCase nineOuterRepairShape84 where
  d := 506
  a := none
  proof := .leaf nineOuterRepairLP84_4 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 506 none) nineOuterRepairLP84_4 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP84_5 : ShapeLPCombo 9 := [
  (27, .score 1), (14, .score 3), (16, .score 4), (14, .score 6), (14, .score 7),
  (14, .score 8), (900, .known 511), (800, .known 510), (800, .known 507), (800, .known 479),
  (295, .fixed 508 true)]

def nineOuterRepairCase84_5 : NineOuterCase nineOuterRepairShape84 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP84_5 (lpPass_from_nineFast nineOuterRepairShape84 (shapeKnown 9 nineOuterRepairShape84)
    (outerFixed nineOuterRepairShape84 508 none) nineOuterRepairLP84_5 nineOuterRepairMask84 nineOuterRepairMask84OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
