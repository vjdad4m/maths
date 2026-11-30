import CardinalityNineOuterRepair124Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP124_0 : ShapeLPCombo 9 := [
  (12, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (20, .score 5),
  (20, .score 6), (15, .score 7), (66, .union 38 11), (18, .union 39 14), (27, .union 41 15),
  (58, .union 67 14), (45, .union 70 11), (10, .union 76 7), (33, .union 97 14), (43, .union 98 7),
  (40, .union 100 11), (39, .union 104 14), (14, .union 112 7), (67, .union 385 44), (41, .union 385 69),
  (10, .union 385 76), (18, .union 385 78), (40, .union 385 114), (36, .union 385 120), (8, .union 386 37),
  (32, .union 386 41), (36, .union 386 67), (23, .union 386 69), (26, .union 386 70), (27, .union 386 74),
  (37, .union 386 116), (73, .union 387 15), (12, .union 387 77), (102, .union 388 35), (29, .union 388 44),
  (55, .union 388 73), (31, .union 388 76), (24, .union 389 42), (25, .union 389 46), (24, .union 390 38),
  (17, .union 390 43), (52, .union 390 76), (40, .union 392 41), (25, .union 392 42), (6, .union 392 67),
  (16, .union 392 71), (102, .union 392 112), (28, .union 392 113), (37, .union 393 70), (42, .union 393 73),
  (80, .union 393 74), (13, .union 394 45), (34, .union 394 69), (16, .union 394 75), (6, .union 394 78),
  (66, .union 395 37), (19, .union 396 38), (60, .union 396 42), (25, .union 398 37), (9, .union 398 44),
  (132, .union 416 13), (22, .union 416 389), (34, .union 417 386), (15, .union 417 390), (27, .union 417 394),
  (88, .union 418 396), (17, .union 420 389), (67, .union 420 391), (78, .union 424 387), (6, .union 424 390),
  (100, .union 448 7), (9, .union 448 397), (43, .union 448 398), (75, .union 449 394), (16, .union 450 11),
  (71, .union 450 389), (31, .union 452 13), (52, .union 452 397), (24, .union 456 14), (58, .union 456 390),
  (900, .known 511), (598, .known 510), (621, .known 509), (614, .known 507), (612, .known 503),
  (800, .known 495), (475, .fixed 127 true)]

def nineOuterRepairCase124_0 : NineOuterCase nineOuterRepairShape124 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP124_0 (lpPass_from_nineFast nineOuterRepairShape124 (shapeKnown 9 nineOuterRepairShape124)
    (outerFixed nineOuterRepairShape124 127 none) nineOuterRepairLP124_0 nineOuterRepairMask124 nineOuterRepairMask124OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP124_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (23, .score 5),
  (12, .score 6), (22, .score 7), (40, .union 38 13), (87, .union 41 7), (4, .union 44 7),
  (7, .union 67 35), (7, .union 70 38), (87, .union 70 42), (41, .union 74 38), (9, .union 76 7),
  (75, .union 97 15), (7, .union 97 69), (51, .union 98 7), (12, .union 98 76), (82, .union 100 73),
  (7, .union 104 73), (158, .union 112 14), (25, .union 113 71), (75, .union 114 71), (16, .union 114 78),
  (68, .union 116 11), (23, .union 116 67), (8, .union 120 15), (63, .union 385 37), (9, .union 385 73),
  (24, .union 385 74), (75, .union 385 104), (131, .union 386 13), (9, .union 386 67), (31, .union 386 78),
  (107, .union 387 76), (4, .union 388 37), (106, .union 388 67), (61, .union 388 74), (80, .union 389 35),
  (18, .union 389 76), (67, .union 390 73), (40, .union 390 74), (20, .union 392 7), (20, .union 392 37),
  (125, .union 392 69), (6, .union 392 70), (42, .union 393 78), (65, .union 393 113), (25, .union 394 69),
  (9, .union 394 77), (11, .union 394 78), (19, .union 394 98), (45, .union 396 44), (20, .union 396 67),
  (38, .union 416 44), (42, .union 416 396), (103, .union 448 11), (13, .union 448 14), (25, .union 448 15),
  (9, .union 448 76), (9, .union 448 389), (7, .union 448 416), (55, .union 449 70), (10, .union 449 76),
  (35, .union 449 394), (9, .union 450 70), (91, .union 450 77), (100, .union 452 75), (8, .union 456 69),
  (83, .union 456 120), (9, .union 456 394), (900, .known 511), (615, .known 510), (615, .known 509),
  (615, .known 507), (615, .known 503), (800, .known 495), (524, .fixed 431 true), (129, .fixed 463 false)]

def nineOuterRepairCase124_1 : NineOuterCase nineOuterRepairShape124 where
  d := 431
  a := none
  proof := .leaf nineOuterRepairLP124_1 (lpPass_from_nineFast nineOuterRepairShape124 (shapeKnown 9 nineOuterRepairShape124)
    (outerFixed nineOuterRepairShape124 431 none) nineOuterRepairLP124_1 nineOuterRepairMask124 nineOuterRepairMask124OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP124_2 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (2, .score 3), (21, .score 5),
  (21, .score 6), (22, .score 7), (19, .union 43 13), (11, .union 44 11), (27, .union 69 14),
  (3, .union 74 13), (75, .union 76 38), (17, .union 97 11), (6, .union 97 13), (23, .union 98 11),
  (23, .union 100 13), (91, .union 104 13), (103, .union 112 14), (16, .union 113 15), (16, .union 114 14),
  (16, .union 116 13), (103, .union 120 15), (56, .union 385 35), (15, .union 385 73), (63, .union 385 76),
  (36, .union 385 78), (15, .union 386 7), (16, .union 386 38), (15, .union 386 42), (63, .union 386 46),
  (56, .union 386 67), (4, .union 386 73), (36, .union 387 35), (64, .union 387 69), (88, .union 388 73),
  (55, .union 388 74), (26, .union 388 78), (11, .union 389 37), (31, .union 389 42), (58, .union 389 74),
  (37, .union 390 41), (63, .union 390 77), (15, .union 392 41), (69, .union 392 43), (15, .union 392 44),
  (48, .union 392 45), (35, .union 392 67), (15, .union 392 74), (15, .union 392 76), (26, .union 392 78),
  (71, .union 393 44), (25, .union 393 46), (91, .union 393 70), (81, .union 394 37), (107, .union 394 41),
  (62, .union 395 44), (23, .union 395 74), (7, .union 395 76), (49, .union 396 11), (113, .union 396 42),
  (25, .union 396 77), (5, .union 397 74), (87, .union 397 75), (40, .union 398 45), (52, .union 398 73),
  (101, .union 416 7), (13, .union 417 14), (13, .union 418 13), (13, .union 420 15), (43, .union 424 7),
  (57, .union 424 13), (101, .union 448 11), (13, .union 449 11), (13, .union 450 15), (13, .union 452 11),
  (69, .union 456 14), (31, .union 456 15), (900, .known 511), (605, .known 510), (605, .known 509),
  (605, .known 507), (770, .known 503), (800, .known 495), (73, .fixed 463 false), (674, .fixed 487 true)]

def nineOuterRepairCase124_2 : NineOuterCase nineOuterRepairShape124 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP124_2 (lpPass_from_nineFast nineOuterRepairShape124 (shapeKnown 9 nineOuterRepairShape124)
    (outerFixed nineOuterRepairShape124 487 none) nineOuterRepairLP124_2 nineOuterRepairMask124 nineOuterRepairMask124OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP124_3 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (8, .score 2), (4, .score 3), (21, .score 5),
  (21, .score 6), (22, .score 7), (4, .union 42 13), (20, .union 46 15), (8, .union 67 38),
  (82, .union 70 35), (32, .union 70 37), (24, .union 76 15), (39, .union 76 46), (21, .union 97 7),
  (19, .union 98 7), (2, .union 98 14), (53, .union 100 7), (82, .union 104 7), (22, .union 108 14),
  (107, .union 112 13), (13, .union 113 11), (13, .union 114 15), (54, .union 116 14), (91, .union 120 14),
  (16, .union 124 11), (73, .union 385 37), (62, .union 385 44), (23, .union 385 46), (63, .union 386 41),
  (14, .union 386 44), (81, .union 386 73), (78, .union 387 44), (88, .union 388 42), (9, .union 388 69),
  (92, .union 388 74), (7, .union 389 69), (112, .union 389 76), (98, .union 390 69), (22, .union 390 71),
  (56, .union 392 15), (9, .union 392 37), (50, .union 392 42), (26, .union 392 67), (50, .union 392 73),
  (10, .union 392 74), (18, .union 392 75), (106, .union 393 38), (50, .union 393 41), (16, .union 394 45),
  (41, .union 394 74), (100, .union 394 77), (21, .union 395 44), (24, .union 395 78), (22, .union 396 39),
  (59, .union 396 43), (41, .union 396 75), (76, .union 396 78), (29, .union 397 41), (18, .union 397 46),
  (48, .union 397 67), (84, .union 398 45), (11, .union 398 73), (30, .union 416 11), (66, .union 416 14),
  (41, .union 420 11), (69, .union 424 13), (9, .union 424 15), (25, .union 448 11), (56, .union 448 13),
  (15, .union 448 15), (41, .union 452 15), (78, .union 456 11), (900, .known 511), (592, .known 510),
  (592, .known 509), (670, .known 507), (739, .known 503), (800, .known 495), (92, .fixed 431 false),
  (531, .fixed 499 true)]

def nineOuterRepairCase124_3 : NineOuterCase nineOuterRepairShape124 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP124_3 (lpPass_from_nineFast nineOuterRepairShape124 (shapeKnown 9 nineOuterRepairShape124)
    (outerFixed nineOuterRepairShape124 499 none) nineOuterRepairLP124_3 nineOuterRepairMask124 nineOuterRepairMask124OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
