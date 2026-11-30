import CardinalityNineOuterRepair50Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP50_0 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (15, .score 6), (14, .score 7), (82, .union 52 41), (35, .union 69 41), (61, .union 69 49),
  (117, .union 81 37), (15, .union 100 84), (64, .union 112 73), (82, .union 385 28), (82, .union 385 76),
  (67, .union 385 100), (82, .union 388 88), (82, .union 388 104), (22, .union 389 84), (61, .union 392 21),
  (30, .union 392 44), (57, .union 392 49), (47, .union 392 56), (8, .union 400 56), (44, .union 400 84),
  (117, .union 400 97), (18, .union 400 112), (8, .union 400 396), (8, .union 408 404), (57, .union 416 21),
  (117, .union 416 25), (21, .union 416 69), (53, .union 417 73), (92, .union 417 396), (92, .union 420 401),
  (20, .union 432 388), (57, .union 432 389), (23, .union 432 393), (117, .union 448 13), (52, .union 448 44),
  (26, .union 448 56), (92, .union 449 408), (53, .union 449 424), (53, .union 452 401), (47, .union 452 424),
  (92, .union 456 404), (8, .union 456 420), (11, .union 464 388), (66, .union 464 389), (23, .union 464 393),
  (100, .union 480 393), (900, .known 511), (628, .known 510), (800, .known 509), (488, .fixed 127 true)]

def nineOuterRepairCase50_0 : NineOuterCase nineOuterRepairShape50 where
  d := 127
  a := none
  proof := .leaf nineOuterRepairLP50_0 (lpPass_from_nineFast nineOuterRepairShape50 (shapeKnown 9 nineOuterRepairShape50)
    (outerFixed nineOuterRepairShape50 127 none) nineOuterRepairLP50_0 nineOuterRepairMask50 nineOuterRepairMask50OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP50_1 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (10, .score 6), (19, .score 7), (69, .union 37 25), (72, .union 41 21), (36, .union 52 13),
  (45, .union 52 44), (5, .union 69 41), (108, .union 69 49), (81, .union 81 76), (35, .union 84 73),
  (6, .union 84 77), (62, .union 97 88), (117, .union 100 73), (7, .union 104 21), (9, .union 104 49),
  (23, .union 105 85), (36, .union 112 76), (48, .union 385 37), (20, .union 385 84), (45, .union 385 101),
  (81, .union 385 112), (82, .union 388 28), (32, .union 388 81), (45, .union 388 104), (23, .union 389 105),
  (13, .union 392 81), (56, .union 392 88), (91, .union 392 97), (48, .union 400 25), (82, .union 400 56),
  (1, .union 400 84), (55, .union 404 393), (38, .union 416 21), (40, .union 416 41), (26, .union 416 81),
  (56, .union 416 104), (40, .union 417 69), (1, .union 424 389), (29, .union 424 400), (55, .union 432 396),
  (81, .union 448 13), (36, .union 448 44), (55, .union 448 84), (23, .union 448 89), (23, .union 449 85),
  (23, .union 449 89), (45, .union 449 113), (55, .union 449 408), (45, .union 452 393), (55, .union 452 401),
  (40, .union 456 77), (60, .union 456 417), (76, .union 464 389), (24, .union 464 424), (45, .union 480 401),
  (55, .union 480 420), (900, .known 511), (628, .known 510), (800, .known 509), (548, .fixed 445 true)]

def nineOuterRepairCase50_1 : NineOuterCase nineOuterRepairShape50 where
  d := 445
  a := none
  proof := .leaf nineOuterRepairLP50_1 (lpPass_from_nineFast nineOuterRepairShape50 (shapeKnown 9 nineOuterRepairShape50)
    (outerFixed nineOuterRepairShape50 445 none) nineOuterRepairLP50_1 nineOuterRepairMask50 nineOuterRepairMask50OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP50_2 : ShapeLPCombo 9 := [
  (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (25, .score 7), (64, .union 37 25), (44, .union 52 44), (61, .union 69 41), (13, .union 73 29),
  (63, .union 73 49), (44, .union 76 28), (36, .union 76 44), (2, .union 76 56), (91, .union 77 53),
  (3, .union 77 57), (52, .union 81 13), (81, .union 84 56), (16, .union 85 41), (12, .union 97 21),
  (55, .union 97 29), (41, .union 100 88), (4, .union 104 44), (38, .union 104 52), (1, .union 104 84),
  (42, .union 104 88), (75, .union 105 21), (38, .union 112 28), (2, .union 112 76), (44, .union 112 100),
  (52, .union 113 37), (41, .union 113 45), (1, .union 385 13), (4, .union 385 25), (23, .union 385 29),
  (2, .union 385 69), (4, .union 385 81), (92, .union 385 89), (86, .union 385 101), (15, .union 385 105),
  (86, .union 388 25), (35, .union 388 41), (2, .union 389 13), (6, .union 389 21), (7, .union 389 41),
  (122, .union 389 49), (6, .union 389 105), (123, .union 392 97), (53, .union 393 45), (90, .union 393 57),
  (7, .union 396 21), (2, .union 400 49), (110, .union 400 73), (8, .union 400 101), (65, .union 401 37),
  (75, .union 401 85), (4, .union 404 73), (6, .union 408 69), (2, .union 416 37), (1, .union 416 49),
  (120, .union 416 69), (12, .union 417 13), (132, .union 417 81), (8, .union 420 25), (9, .union 424 25),
  (6, .union 432 41), (123, .union 448 13), (78, .union 449 21), (66, .union 449 41), (7, .union 452 25),
  (9, .union 456 21), (6, .union 464 37), (9, .union 480 25), (900, .known 511), (800, .known 510),
  (800, .known 509), (700, .fixed 508 true)]

def nineOuterRepairCase50_2 : NineOuterCase nineOuterRepairShape50 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP50_2 (lpPass_from_nineFast nineOuterRepairShape50 (shapeKnown 9 nineOuterRepairShape50)
    (outerFixed nineOuterRepairShape50 508 none) nineOuterRepairLP50_2 nineOuterRepairMask50 nineOuterRepairMask50OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
