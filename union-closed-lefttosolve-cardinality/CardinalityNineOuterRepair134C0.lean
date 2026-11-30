import CardinalityNineOuterRepair134Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP134_0 : ShapeLPCombo 9 := [
  (11, .score 0), (12, .score 1), (10, .score 2), (13, .score 3), (16, .score 4),
  (13, .score 5), (25, .score 8), (33, .union 29 7), (40, .union 30 25), (34, .union 35 25),
  (102, .union 37 26), (18, .union 37 28), (30, .union 38 25), (12, .union 38 26), (53, .union 41 28),
  (49, .union 41 38), (3, .union 43 28), (32, .union 49 38), (78, .union 49 42), (45, .union 50 37),
  (27, .union 51 29), (64, .union 52 46), (6, .union 53 14), (51, .union 53 42), (41, .union 54 41),
  (28, .union 56 38), (10, .union 56 39), (13, .union 60 49), (52, .union 259 11), (3, .union 259 30),
  (6, .union 259 51), (52, .union 261 21), (28, .union 261 23), (55, .union 262 45), (12, .union 262 58),
  (57, .union 265 22), (44, .union 266 15), (62, .union 268 39), (39, .union 273 28), (26, .union 274 22),
  (23, .union 276 22), (14, .union 276 39), (7, .union 276 60), (22, .union 280 25), (55, .union 289 7),
  (42, .union 290 14), (7, .union 292 7), (53, .union 292 56), (18, .union 296 14), (19, .union 296 28),
  (20, .union 304 7), (97, .union 448 11), (88, .union 448 14), (37, .union 448 27), (29, .union 449 22),
  (147, .union 449 44), (121, .union 450 13), (38, .union 450 23), (45, .union 452 15), (112, .union 452 35),
  (26, .union 452 45), (97, .union 453 21), (46, .union 456 13), (55, .union 456 43), (54, .union 456 50),
  (131, .union 464 19), (13, .union 466 50), (57, .union 480 7), (65, .union 480 52), (28, .union 480 57),
  (16, .union 488 56), (15, .union 488 60), (900, .known 511), (621, .known 510), (590, .known 509),
  (634, .known 507), (579, .known 503), (535, .known 495), (573, .known 479), (700, .fixed 319 true)]

def nineOuterRepairCase134_0 : NineOuterCase nineOuterRepairShape134 where
  d := 319
  a := none
  proof := .leaf nineOuterRepairLP134_0 (lpPass_from_nineFast nineOuterRepairShape134 (shapeKnown 9 nineOuterRepairShape134)
    (outerFixed nineOuterRepairShape134 319 none) nineOuterRepairLP134_0 nineOuterRepairMask134 nineOuterRepairMask134OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP134_1 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (14, .score 3), (4, .score 4),
  (13, .score 5), (26, .score 8), (55, .union 27 23), (8, .union 29 23), (4, .union 30 7),
  (110, .union 37 26), (48, .union 38 21), (56, .union 41 19), (16, .union 41 38), (51, .union 42 13),
  (99, .union 44 7), (69, .union 49 14), (11, .union 49 44), (25, .union 52 29), (8, .union 52 51),
  (48, .union 54 29), (31, .union 57 22), (34, .union 58 52), (15, .union 60 21), (5, .union 60 25),
  (2, .union 60 26), (20, .union 60 58), (18, .union 259 52), (18, .union 261 25), (18, .union 262 56),
  (18, .union 265 52), (18, .union 266 23), (18, .union 268 13), (81, .union 273 22), (8, .union 273 56),
  (89, .union 274 25), (27, .union 276 21), (27, .union 276 49), (17, .union 276 50), (18, .union 276 52),
  (78, .union 280 30), (11, .union 280 52), (26, .union 289 13), (26, .union 290 58), (26, .union 292 49),
  (26, .union 296 57), (56, .union 304 19), (22, .union 304 21), (18, .union 304 56), (62, .union 448 19),
  (24, .union 448 35), (48, .union 448 49), (83, .union 448 51), (75, .union 449 35), (61, .union 449 53),
  (112, .union 450 28), (25, .union 450 42), (21, .union 452 22), (116, .union 452 50), (103, .union 456 11),
  (34, .union 456 14), (8, .union 464 13), (62, .union 464 21), (62, .union 464 25), (62, .union 464 28),
  (34, .union 464 42), (77, .union 465 56), (34, .union 465 57), (41, .union 466 22), (26, .union 466 27),
  (44, .union 466 38), (62, .union 472 26), (38, .union 472 41), (11, .union 472 58), (48, .union 480 52),
  (48, .union 480 56), (50, .union 480 60), (12, .union 481 35), (12, .union 484 56), (2, .union 496 38),
  (48, .union 496 50), (30, .union 496 53), (43, .union 496 54), (900, .known 511), (559, .known 510),
  (559, .known 509), (559, .known 507), (559, .known 503), (731, .known 495), (577, .known 479),
  (443, .fixed 463 true)]

def nineOuterRepairCase134_1 : NineOuterCase nineOuterRepairShape134 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP134_1 (lpPass_from_nineFast nineOuterRepairShape134 (shapeKnown 9 nineOuterRepairShape134)
    (outerFixed nineOuterRepairShape134 463 none) nineOuterRepairLP134_1 nineOuterRepairMask134 nineOuterRepairMask134OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
