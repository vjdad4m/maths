import CardinalityNineOuterRepair83Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP83_0 : ShapeLPCombo 9 := [
  (11, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (79, .union 84 13), (89, .union 88 69), (100, .union 137 30),
  (26, .union 145 69), (11, .union 145 140), (36, .union 148 13), (89, .union 193 76), (40, .union 196 152),
  (33, .union 200 140), (22, .union 208 28), (33, .union 208 196), (33, .union 208 200), (39, .union 261 28),
  (30, .union 261 73), (89, .union 265 81), (26, .union 265 145), (12, .union 268 28), (30, .union 273 133),
  (44, .union 273 268), (36, .union 276 25), (33, .union 276 148), (16, .union 276 196), (56, .union 280 21),
  (44, .union 321 140), (51, .union 321 145), (19, .union 321 148), (33, .union 324 268), (41, .union 324 273),
  (20, .union 336 21), (22, .union 336 200), (47, .union 336 261), (26, .union 385 81), (89, .union 385 328),
  (49, .union 388 152), (26, .union 388 193), (14, .union 388 324), (79, .union 392 25), (10, .union 392 84),
  (39, .union 400 21), (16, .union 400 28), (33, .union 400 280), (85, .union 448 73), (4, .union 448 276),
  (85, .union 480 133), (15, .union 480 137), (900, .known 511), (611, .known 510), (800, .known 509),
  (800, .known 479), (478, .fixed 223 true)]

def nineOuterRepairCase83_0 : NineOuterCase nineOuterRepairShape83 where
  d := 223
  a := none
  proof := .leaf nineOuterRepairLP83_0 (lpPass_from_nineFast nineOuterRepairShape83 (shapeKnown 9 nineOuterRepairShape83)
    (outerFixed nineOuterRepairShape83 223 none) nineOuterRepairLP83_0 nineOuterRepairMask83 nineOuterRepairMask83OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP83_1 : ShapeLPCombo 9 := [
  (11, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (900, .known 511), (611, .known 510), (800, .known 509),
  (800, .known 479), (700, .fixed 477 true)]

def nineOuterRepairCase83_1 : NineOuterCase nineOuterRepairShape83 where
  d := 477
  a := none
  proof := .leaf nineOuterRepairLP83_1 (lpPass_from_nineFast nineOuterRepairShape83 (shapeKnown 9 nineOuterRepairShape83)
    (outerFixed nineOuterRepairShape83 477 none) nineOuterRepairLP83_1 nineOuterRepairMask83 nineOuterRepairMask83OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP83_2 : ShapeLPCombo 9 := [
  (11, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 6),
  (15, .score 7), (15, .score 8), (15, .union 69 25), (100, .union 69 30), (43, .union 81 28),
  (30, .union 84 73), (26, .union 133 73), (89, .union 133 76), (33, .union 152 28), (56, .union 152 81),
  (59, .union 196 73), (70, .union 208 25), (19, .union 208 148), (33, .union 261 84), (70, .union 261 193),
  (26, .union 265 193), (89, .union 265 200), (26, .union 268 84), (4, .union 268 140), (30, .union 273 140),
  (59, .union 273 268), (56, .union 276 137), (56, .union 280 145), (115, .union 321 21), (89, .union 324 13),
  (30, .union 328 25), (26, .union 336 13), (19, .union 336 193), (11, .union 336 261), (33, .union 336 280),
  (56, .union 385 140), (59, .union 385 328), (26, .union 388 273), (33, .union 388 276), (59, .union 392 145),
  (30, .union 392 388), (13, .union 400 28), (17, .union 400 81), (59, .union 400 137), (89, .union 448 88),
  (70, .union 480 148), (30, .union 480 196), (900, .known 511), (611, .known 510), (800, .known 509),
  (800, .known 479), (533, .fixed 478 true)]

def nineOuterRepairCase83_2 : NineOuterCase nineOuterRepairShape83 where
  d := 478
  a := none
  proof := .leaf nineOuterRepairLP83_2 (lpPass_from_nineFast nineOuterRepairShape83 (shapeKnown 9 nineOuterRepairShape83)
    (outerFixed nineOuterRepairShape83 478 none) nineOuterRepairLP83_2 nineOuterRepairMask83 nineOuterRepairMask83OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
