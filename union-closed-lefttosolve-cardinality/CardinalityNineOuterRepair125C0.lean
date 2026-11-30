import CardinalityNineOuterRepair125Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP125_0 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (18, .score 4), (18, .score 5),
  (19, .score 7), (17, .score 8), (84, .union 35 22), (16, .union 49 7), (73, .union 57 23),
  (55, .union 60 39), (27, .union 131 22), (111, .union 131 37), (65, .union 133 50), (30, .union 134 56),
  (41, .union 145 7), (33, .union 145 56), (5, .union 146 58), (75, .union 161 21), (18, .union 164 52),
  (8, .union 176 38), (3, .union 176 134), (62, .union 259 21), (30, .union 259 37), (61, .union 259 162),
  (14, .union 261 39), (68, .union 261 58), (70, .union 261 146), (66, .union 262 49), (4, .union 262 51),
  (2, .union 262 135), (57, .union 262 164), (21, .union 263 38), (9, .union 263 53), (9, .union 263 54),
  (16, .union 273 134), (27, .union 274 7), (62, .union 274 35), (89, .union 276 134), (18, .union 277 39),
  (11, .union 278 60), (74, .union 289 133), (15, .union 289 262), (82, .union 290 56), (7, .union 290 278),
  (5, .union 291 22), (13, .union 291 135), (8, .union 292 7), (17, .union 292 50), (64, .union 292 52),
  (18, .union 293 23), (18, .union 294 58), (25, .union 304 60), (18, .union 312 57), (9, .union 385 262),
  (73, .union 385 273), (7, .union 386 7), (75, .union 386 148), (4, .union 387 37), (5, .union 387 51),
  (82, .union 388 7), (9, .union 389 21), (9, .union 390 275), (18, .union 400 7), (4, .union 416 39),
  (14, .union 416 162), (145, .union 448 19), (67, .union 449 135), (24, .union 449 263), (29, .union 450 22),
  (62, .union 450 38), (55, .union 452 38), (36, .union 452 263), (9, .union 464 7), (9, .union 480 275),
  (900, .known 511), (645, .known 510), (645, .known 509), (645, .known 507), (800, .known 503),
  (800, .known 447), (442, .fixed 191 true)]

def nineOuterRepairCase125_0 : NineOuterCase nineOuterRepairShape125 where
  d := 191
  a := none
  proof := .leaf nineOuterRepairLP125_0 (lpPass_from_nineFast nineOuterRepairShape125 (shapeKnown 9 nineOuterRepairShape125)
    (outerFixed nineOuterRepairShape125 191 none) nineOuterRepairLP125_0 nineOuterRepairMask125 nineOuterRepairMask125OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP125_1 : ShapeLPCombo 9 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (18, .score 4), (18, .score 5),
  (19, .score 7), (17, .score 8), (900, .known 511), (645, .known 510), (645, .known 509),
  (645, .known 507), (800, .known 503), (800, .known 447), (700, .fixed 439 true)]

def nineOuterRepairCase125_1 : NineOuterCase nineOuterRepairShape125 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP125_1 (lpPass_from_nineFast nineOuterRepairShape125 (shapeKnown 9 nineOuterRepairShape125)
    (outerFixed nineOuterRepairShape125 439 none) nineOuterRepairLP125_1 nineOuterRepairMask125 nineOuterRepairMask125OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP125_2 : ShapeLPCombo 9 := [
  (91, .score 0), (84, .score 1), (84, .score 2), (185, .score 4), (185, .score 5),
  (185, .score 7), (185, .score 8), (9000, .known 511), (6455, .known 510), (6569, .known 509),
  (6569, .known 507), (8000, .known 503), (8000, .known 447), (5737, .fixed 443 true)]

def nineOuterRepairCase125_2 : NineOuterCase nineOuterRepairShape125 where
  d := 443
  a := none
  proof := .leaf nineOuterRepairLP125_2 (lpPass_from_nineFast nineOuterRepairShape125 (shapeKnown 9 nineOuterRepairShape125)
    (outerFixed nineOuterRepairShape125 443 none) nineOuterRepairLP125_2 nineOuterRepairMask125 nineOuterRepairMask125OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP125_3 : ShapeLPCombo 9 := [
  (11, .score 0), (6, .score 1), (6, .score 2), (19, .score 4), (19, .score 5),
  (19, .score 7), (19, .score 8), (49, .union 35 21), (32, .union 37 22), (90, .union 56 7),
  (15, .union 58 7), (11, .union 60 37), (40, .union 131 21), (41, .union 131 62), (22, .union 133 22),
  (89, .union 133 50), (16, .union 134 23), (3, .union 134 39), (56, .union 134 49), (22, .union 135 57),
  (40, .union 146 38), (3, .union 146 135), (43, .union 150 58), (56, .union 161 148), (4, .union 162 148),
  (78, .union 164 7), (81, .union 259 22), (63, .union 259 134), (52, .union 261 38), (44, .union 261 56),
  (31, .union 261 60), (17, .union 261 134), (35, .union 262 57), (58, .union 262 60), (85, .union 262 162),
  (29, .union 263 35), (43, .union 263 54), (43, .union 263 166), (33, .union 273 39), (23, .union 273 134),
  (25, .union 274 35), (63, .union 274 131), (89, .union 276 37), (43, .union 278 39), (56, .union 289 23),
  (33, .union 290 133), (56, .union 290 145), (54, .union 292 52), (35, .union 292 135), (43, .union 294 22),
  (56, .union 385 21), (73, .union 386 19), (15, .union 386 38), (36, .union 388 39), (42, .union 388 58),
  (43, .union 390 23), (50, .union 448 7), (13, .union 448 37), (70, .union 448 38), (46, .union 449 146),
  (11, .union 449 388), (35, .union 450 52), (54, .union 450 135), (11, .union 450 164), (71, .union 452 19),
  (29, .union 452 148), (41, .union 454 35), (900, .known 511), (611, .known 510), (692, .known 509),
  (692, .known 507), (800, .known 503), (800, .known 447), (510, .fixed 505 true)]

def nineOuterRepairCase125_3 : NineOuterCase nineOuterRepairShape125 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP125_3 (lpPass_from_nineFast nineOuterRepairShape125 (shapeKnown 9 nineOuterRepairShape125)
    (outerFixed nineOuterRepairShape125 505 none) nineOuterRepairLP125_3 nineOuterRepairMask125 nineOuterRepairMask125OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
