import CardinalityNineOuterRepair110Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP110_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (17, .score 4), (17, .score 5),
  (17, .score 6), (17, .score 7), (27, .union 37 19), (91, .union 37 22), (7, .union 39 19),
  (3, .union 67 21), (41, .union 70 23), (41, .union 71 38), (81, .union 81 7), (83, .union 100 7),
  (89, .union 385 38), (8, .union 385 49), (75, .union 385 50), (3, .union 385 69), (34, .union 385 112),
  (33, .union 386 49), (29, .union 386 52), (83, .union 386 84), (29, .union 386 120), (42, .union 387 22),
  (3, .union 387 35), (57, .union 387 39), (53, .union 387 97), (100, .union 388 19), (3, .union 388 37),
  (3, .union 388 38), (23, .union 388 71), (83, .union 388 98), (43, .union 389 49), (2, .union 389 81),
  (83, .union 389 82), (8, .union 390 50), (9, .union 390 52), (124, .union 390 69), (45, .union 391 52),
  (31, .union 391 97), (130, .union 400 35), (3, .union 400 387), (3, .union 400 390), (7, .union 402 69),
  (93, .union 404 70), (3, .union 404 385), (5, .union 404 387), (130, .union 416 21), (30, .union 416 67),
  (100, .union 417 67), (18, .union 432 7), (18, .union 432 390), (81, .union 448 402), (80, .union 448 420),
  (23, .union 449 23), (13, .union 449 37), (3, .union 449 387), (26, .union 449 400), (12, .union 449 402),
  (3, .union 449 418), (20, .union 449 420), (100, .union 450 401), (3, .union 452 390), (97, .union 452 418),
  (36, .union 464 389), (36, .union 480 386), (900, .known 511), (624, .known 510), (624, .known 509),
  (624, .known 507), (800, .known 503), (450, .fixed 127 true)]

def nineOuterRepairCase110_0 : NineOuterCase nineOuterRepairShape110 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP110_0 (lpPass_from_nineFast nineOuterRepairShape110 (shapeKnown 9 nineOuterRepairShape110)
    (outerFixed nineOuterRepairShape110 127 none) nineOuterRepairLP110_0 nineOuterRepairMask110 nineOuterRepairMask110OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP110_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (18, .score 4), (18, .score 5),
  (10, .score 6), (25, .score 7), (102, .union 35 21), (3, .union 35 22), (14, .union 52 39),
  (19, .union 67 37), (36, .union 67 50), (67, .union 67 52), (37, .union 69 49), (46, .union 70 50),
  (54, .union 81 38), (53, .union 82 39), (17, .union 83 71), (14, .union 84 67), (1, .union 85 51),
  (1, .union 85 53), (1, .union 85 54), (2, .union 86 23), (79, .union 97 82), (38, .union 97 84),
  (5, .union 98 81), (69, .union 99 86), (17, .union 100 7), (4, .union 100 82), (34, .union 101 49),
  (35, .union 101 83), (10, .union 112 69), (71, .union 112 70), (11, .union 120 49), (56, .union 120 69),
  (11, .union 120 98), (11, .union 120 100), (135, .union 385 22), (24, .union 385 38), (87, .union 386 98),
  (71, .union 386 100), (83, .union 387 19), (17, .union 387 23), (35, .union 388 37), (84, .union 388 84),
  (31, .union 388 98), (8, .union 388 100), (53, .union 389 23), (15, .union 389 70), (32, .union 389 71),
  (81, .union 390 37), (1, .union 390 39), (17, .union 390 97), (2, .union 391 39), (47, .union 400 67),
  (58, .union 400 69), (31, .union 401 7), (31, .union 402 35), (31, .union 404 70), (103, .union 416 7),
  (29, .union 417 69), (7, .union 418 67), (22, .union 418 100), (29, .union 420 7), (55, .union 448 19),
  (35, .union 448 21), (67, .union 448 85), (37, .union 449 38), (62, .union 449 71), (30, .union 450 71),
  (69, .union 450 102), (21, .union 452 38), (77, .union 452 81), (11, .union 464 7), (19, .union 464 83),
  (27, .union 480 70), (900, .known 511), (631, .known 510), (631, .known 509), (631, .known 507),
  (800, .known 503), (548, .fixed 439 true)]

def nineOuterRepairCase110_1 : NineOuterCase nineOuterRepairShape110 where
  d := 439
  a := none
  proof := .leaf nineOuterRepairLP110_1 (lpPass_from_nineFast nineOuterRepairShape110 (shapeKnown 9 nineOuterRepairShape110)
    (outerFixed nineOuterRepairShape110 439 none) nineOuterRepairLP110_1 nineOuterRepairMask110 nineOuterRepairMask110OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP110_2 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (2, .score 2), (18, .score 4), (18, .score 5),
  (18, .score 6), (24, .score 7), (37, .union 37 22), (49, .union 67 50), (10, .union 69 22),
  (82, .union 69 49), (37, .union 70 37), (15, .union 70 52), (27, .union 71 23), (68, .union 71 53),
  (49, .union 81 35), (33, .union 81 37), (105, .union 84 38), (6, .union 85 37), (37, .union 86 39),
  (49, .union 97 19), (33, .union 97 22), (21, .union 98 21), (61, .union 98 82), (69, .union 101 23),
  (24, .union 102 21), (29, .union 112 7), (2, .union 116 7), (23, .union 120 7), (72, .union 385 52),
  (86, .union 385 67), (1, .union 385 101), (73, .union 386 19), (86, .union 386 35), (13, .union 387 19),
  (42, .union 387 23), (43, .union 387 71), (33, .union 388 50), (21, .union 388 82), (32, .union 388 84),
  (33, .union 388 86), (83, .union 388 100), (11, .union 388 102), (49, .union 389 52), (2, .union 389 53),
  (64, .union 389 85), (53, .union 389 100), (98, .union 390 21), (35, .union 390 39), (35, .union 390 102),
  (70, .union 391 54), (13, .union 391 69), (36, .union 400 39), (32, .union 400 69), (37, .union 400 70),
  (30, .union 401 37), (30, .union 402 39), (48, .union 404 37), (52, .union 404 69), (105, .union 416 7),
  (30, .union 417 22), (30, .union 418 22), (100, .union 420 70), (50, .union 448 22), (55, .union 448 38),
  (30, .union 449 21), (30, .union 450 38), (84, .union 452 7), (16, .union 452 21), (900, .known 511),
  (628, .known 510), (628, .known 509), (761, .known 507), (800, .known 503), (665, .fixed 499 true)]

def nineOuterRepairCase110_2 : NineOuterCase nineOuterRepairShape110 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP110_2 (lpPass_from_nineFast nineOuterRepairShape110 (shapeKnown 9 nineOuterRepairShape110)
    (outerFixed nineOuterRepairShape110 499 none) nineOuterRepairLP110_2 nineOuterRepairMask110 nineOuterRepairMask110OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP110_3 : ShapeLPCombo 9 := [
  (10, .score 0), (6, .score 1), (6, .score 2), (18, .score 4), (18, .score 5),
  (18, .score 6), (25, .score 7), (32, .union 35 22), (32, .union 67 21), (14, .union 67 50),
  (5, .union 67 51), (32, .union 69 35), (15, .union 70 49), (12, .union 70 51), (31, .union 70 54),
  (37, .union 71 53), (46, .union 71 54), (15, .union 81 37), (67, .union 81 49), (78, .union 82 38),
  (27, .union 83 35), (10, .union 83 37), (88, .union 84 37), (37, .union 85 38), (3, .union 86 39),
  (82, .union 97 22), (76, .union 98 19), (27, .union 98 50), (37, .union 99 19), (19, .union 100 21),
  (27, .union 100 52), (37, .union 101 21), (32, .union 112 7), (27, .union 120 7), (18, .union 385 22),
  (49, .union 385 35), (35, .union 385 37), (49, .union 385 67), (49, .union 386 19), (73, .union 386 50),
  (36, .union 386 52), (25, .union 386 84), (127, .union 387 23), (49, .union 388 21), (14, .union 388 37),
  (31, .union 388 39), (21, .union 388 51), (68, .union 388 100), (43, .union 389 39), (49, .union 389 69),
  (35, .union 389 82), (16, .union 390 71), (74, .union 390 86), (77, .union 390 102), (51, .union 391 52),
  (17, .union 391 70), (10, .union 391 98), (6, .union 400 38), (96, .union 400 70), (23, .union 401 70),
  (63, .union 402 67), (63, .union 404 39), (71, .union 416 7), (31, .union 416 22), (23, .union 417 69),
  (21, .union 418 21), (42, .union 418 71), (5, .union 420 21), (58, .union 420 69), (30, .union 448 22),
  (72, .union 448 38), (23, .union 449 35), (49, .union 450 7), (14, .union 450 23), (63, .union 452 7),
  (900, .known 511), (622, .known 510), (698, .known 509), (698, .known 507), (800, .known 503),
  (520, .fixed 505 true)]

def nineOuterRepairCase110_3 : NineOuterCase nineOuterRepairShape110 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP110_3 (lpPass_from_nineFast nineOuterRepairShape110 (shapeKnown 9 nineOuterRepairShape110)
    (outerFixed nineOuterRepairShape110 505 none) nineOuterRepairLP110_3 nineOuterRepairMask110 nineOuterRepairMask110OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
