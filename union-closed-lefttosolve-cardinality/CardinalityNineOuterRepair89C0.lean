import CardinalityNineOuterRepair89Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP89_0 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (15, .score 3), (15, .score 4), (15, .score 5),
  (15, .score 6), (19, .score 7), (40, .union 42 27), (82, .union 56 11), (63, .union 67 25),
  (44, .union 67 26), (45, .union 67 51), (15, .union 73 19), (25, .union 74 41), (92, .union 74 49),
  (47, .union 81 41), (1, .union 97 42), (45, .union 97 43), (51, .union 98 73), (45, .union 99 83),
  (32, .union 385 42), (45, .union 385 75), (56, .union 385 81), (58, .union 385 82), (56, .union 386 50),
  (14, .union 386 81), (82, .union 386 88), (43, .union 386 104), (5, .union 387 27), (25, .union 387 49),
  (37, .union 387 82), (62, .union 392 50), (38, .union 392 104), (60, .union 392 112), (17, .union 393 26),
  (38, .union 393 98), (39, .union 400 11), (44, .union 400 42), (20, .union 400 97), (100, .union 401 394),
  (56, .union 402 26), (44, .union 402 393), (55, .union 408 25), (137, .union 416 19), (22, .union 416 82),
  (44, .union 417 41), (56, .union 417 400), (51, .union 418 73), (31, .union 424 11), (23, .union 424 387),
  (29, .union 432 35), (106, .union 448 35), (28, .union 448 98), (26, .union 448 432), (51, .union 449 97),
  (49, .union 449 418), (18, .union 450 35), (55, .union 456 450), (55, .union 464 387), (22, .union 480 112),
  (5, .union 480 385), (28, .union 480 450), (900, .known 511), (628, .known 510), (628, .known 509),
  (800, .known 507), (412, .fixed 127 true)]

def nineOuterRepairCase89_0 : NineOuterCase nineOuterRepairShape89 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP89_0 (lpPass_from_nineFast nineOuterRepairShape89 (shapeKnown 9 nineOuterRepairShape89)
    (outerFixed nineOuterRepairShape89 127 none) nineOuterRepairLP89_0 nineOuterRepairMask89 nineOuterRepairMask89OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP89_1 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (17, .score 3), (14, .score 4), (14, .score 5),
  (10, .score 6), (24, .score 7), (18, .union 35 26), (26, .union 41 26), (36, .union 56 43),
  (43, .union 56 51), (70, .union 67 25), (60, .union 73 49), (56, .union 74 49), (6, .union 81 41),
  (110, .union 81 42), (78, .union 88 35), (16, .union 88 49), (8, .union 89 83), (18, .union 97 25),
  (44, .union 97 50), (78, .union 98 41), (3, .union 98 56), (87, .union 104 50), (23, .union 104 81),
  (20, .union 105 83), (21, .union 106 81), (32, .union 112 74), (115, .union 385 82), (44, .union 385 97),
  (16, .union 386 88), (44, .union 386 98), (99, .union 386 112), (36, .union 387 27), (64, .union 387 99),
  (78, .union 392 11), (32, .union 392 67), (22, .union 393 25), (14, .union 393 74), (36, .union 394 74),
  (44, .union 400 19), (53, .union 400 97), (34, .union 400 98), (56, .union 401 67), (8, .union 401 105),
  (28, .union 402 89), (36, .union 402 90), (16, .union 416 11), (116, .union 416 19), (21, .union 417 51),
  (35, .union 417 83), (7, .union 417 105), (9, .union 418 67), (4, .union 418 82), (36, .union 418 99),
  (16, .union 418 106), (6, .union 432 82), (22, .union 432 114), (15, .union 448 11), (67, .union 448 26),
  (78, .union 448 73), (29, .union 449 11), (7, .union 449 75), (64, .union 449 113), (65, .union 450 75),
  (35, .union 450 82), (36, .union 456 83), (22, .union 464 67), (42, .union 464 114), (64, .union 480 35),
  (900, .known 511), (628, .known 510), (628, .known 509), (800, .known 507), (548, .fixed 443 true)]

def nineOuterRepairCase89_1 : NineOuterCase nineOuterRepairShape89 where
  d := 443
  a := none
  proof := .leaf nineOuterRepairLP89_1 (lpPass_from_nineFast nineOuterRepairShape89 (shapeKnown 9 nineOuterRepairShape89)
    (outerFixed nineOuterRepairShape89 443 none) nineOuterRepairLP89_1 nineOuterRepairMask89 nineOuterRepairMask89OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP89_2 : ShapeLPCombo 9 := [
  (10, .score 0), (5, .score 1), (15, .score 3), (15, .score 4), (15, .score 5),
  (15, .score 6), (24, .score 7), (38, .union 35 25), (27, .union 58 19), (66, .union 67 49),
  (16, .union 73 50), (9, .union 73 56), (66, .union 74 35), (32, .union 74 50), (19, .union 75 58),
  (117, .union 81 41), (89, .union 82 42), (56, .union 82 73), (10, .union 83 75), (52, .union 88 49),
  (75, .union 97 26), (92, .union 99 27), (82, .union 104 19), (15, .union 112 56), (30, .union 112 88),
  (79, .union 385 26), (31, .union 385 42), (49, .union 385 50), (16, .union 386 42), (22, .union 386 43),
  (56, .union 386 50), (56, .union 386 98), (46, .union 386 106), (54, .union 387 43), (92, .union 387 51),
  (14, .union 392 19), (19, .union 392 67), (90, .union 392 98), (46, .union 393 35), (8, .union 393 43),
  (36, .union 394 73), (18, .union 394 83), (46, .union 394 90), (79, .union 400 25), (8, .union 400 67),
  (36, .union 400 112), (7, .union 401 98), (46, .union 401 114), (71, .union 402 67), (29, .union 402 83),
  (8, .union 408 67), (57, .union 416 19), (58, .union 416 56), (9, .union 416 75), (54, .union 417 75),
  (37, .union 418 11), (20, .union 418 83), (43, .union 418 97), (8, .union 424 43), (8, .union 432 19),
  (124, .union 448 11), (39, .union 449 35), (15, .union 449 83), (27, .union 450 11), (17, .union 450 42),
  (56, .union 450 74), (8, .union 456 82), (8, .union 464 67), (8, .union 480 67), (900, .known 511),
  (628, .known 510), (716, .known 509), (800, .known 507), (626, .fixed 505 true)]

def nineOuterRepairCase89_2 : NineOuterCase nineOuterRepairShape89 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP89_2 (lpPass_from_nineFast nineOuterRepairShape89 (shapeKnown 9 nineOuterRepairShape89)
    (outerFixed nineOuterRepairShape89 505 none) nineOuterRepairLP89_2 nineOuterRepairMask89 nineOuterRepairMask89OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP89_3 : ShapeLPCombo 9 := [
  (6, .score 0), (6, .score 1), (17, .score 3), (17, .score 4), (17, .score 5),
  (17, .score 6), (22, .score 7), (64, .union 41 19), (9, .union 49 11), (72, .union 67 42),
  (72, .union 67 49), (65, .union 73 19), (33, .union 73 56), (6, .union 74 49), (51, .union 75 51),
  (56, .union 81 42), (7, .union 82 73), (56, .union 97 25), (2, .union 97 27), (50, .union 97 88),
  (98, .union 98 27), (50, .union 112 74), (72, .union 385 25), (111, .union 385 26), (22, .union 385 73),
  (72, .union 386 50), (11, .union 386 56), (72, .union 386 74), (50, .union 386 104), (49, .union 387 51),
  (6, .union 387 56), (49, .union 387 75), (61, .union 387 83), (35, .union 387 99), (56, .union 392 50),
  (72, .union 392 81), (56, .union 393 19), (44, .union 393 41), (50, .union 394 43), (26, .union 394 67),
  (39, .union 395 83), (17, .union 400 26), (111, .union 400 35), (35, .union 401 67), (65, .union 401 99),
  (20, .union 402 41), (24, .union 402 394), (50, .union 403 43), (117, .union 416 11), (11, .union 416 97),
  (41, .union 417 49), (6, .union 417 402), (70, .union 418 82), (50, .union 419 82), (80, .union 448 11),
  (21, .union 448 19), (9, .union 448 97), (17, .union 448 418), (30, .union 449 98), (11, .union 449 395),
  (52, .union 449 417), (7, .union 449 418), (95, .union 450 35), (5, .union 450 418), (50, .union 451 402),
  (900, .known 511), (706, .known 510), (706, .known 509), (800, .known 507), (533, .fixed 508 true)]

def nineOuterRepairCase89_3 : NineOuterCase nineOuterRepairShape89 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP89_3 (lpPass_from_nineFast nineOuterRepairShape89 (shapeKnown 9 nineOuterRepairShape89)
    (outerFixed nineOuterRepairShape89 508 none) nineOuterRepairLP89_3 nineOuterRepairMask89 nineOuterRepairMask89OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
