import CardinalityNineOuterRepair90Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP90_0 : ShapeLPCombo 9 := [
  (11, .score 0), (22, .score 2), (22, .score 3), (11, .score 5), (11, .score 6),
  (11, .score 7), (11, .score 8), (98, .union 97 14), (18, .union 97 44), (89, .union 196 161),
  (48, .union 224 69), (39, .union 224 73), (20, .union 225 13), (8, .union 225 140), (30, .union 261 224),
  (46, .union 265 161), (45, .union 265 225), (18, .union 268 225), (91, .union 289 137), (6, .union 289 164),
  (14, .union 289 200), (27, .union 292 161), (61, .union 292 193), (46, .union 296 97), (42, .union 296 224),
  (12, .union 321 15), (19, .union 321 41), (89, .union 321 100), (9, .union 321 142), (9, .union 321 270),
  (16, .union 324 193), (9, .union 352 46), (18, .union 352 76), (91, .union 352 133), (42, .union 352 261),
  (6, .union 353 37), (39, .union 353 200), (29, .union 353 328), (89, .union 385 104), (73, .union 385 324),
  (5, .union 388 193), (51, .union 388 289), (9, .union 388 353), (80, .union 392 193), (9, .union 392 353),
  (43, .union 416 69), (52, .union 416 73), (3, .union 416 164), (37, .union 416 200), (25, .union 416 321),
  (52, .union 417 164), (85, .union 448 37), (25, .union 448 41), (28, .union 448 164), (19, .union 448 261),
  (3, .union 448 328), (10, .union 449 140), (57, .union 449 328), (24, .union 449 388), (48, .union 480 41),
  (9, .union 480 78), (31, .union 480 168), (1, .union 480 296), (58, .union 496 168), (39, .union 496 417),
  (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 495), (528, .fixed 239 true)]

def nineOuterRepairCase90_0 : NineOuterCase nineOuterRepairShape90 where
  d := 239
  a := none
  proof := .leaf nineOuterRepairLP90_0 (lpPass_from_nineFast nineOuterRepairShape90 (shapeKnown 9 nineOuterRepairShape90)
    (outerFixed nineOuterRepairShape90 239 none) nineOuterRepairLP90_0 nineOuterRepairMask90 nineOuterRepairMask90OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP90_1 : ShapeLPCombo 9 := [
  (11, .score 0), (17, .score 2), (17, .score 3), (14, .score 5), (14, .score 6),
  (14, .score 7), (14, .score 8), (18, .union 44 41), (18, .union 73 69), (36, .union 76 37),
  (2, .union 78 69), (89, .union 100 41), (18, .union 137 104), (68, .union 142 97), (44, .union 164 69),
  (10, .union 168 14), (68, .union 168 46), (11, .union 168 69), (25, .union 193 14), (89, .union 196 137),
  (23, .union 200 104), (36, .union 224 15), (6, .union 225 37), (107, .union 261 193), (63, .union 265 97),
  (43, .union 265 161), (64, .union 268 161), (68, .union 270 224), (106, .union 289 14), (26, .union 289 225),
  (89, .union 296 73), (11, .union 321 44), (23, .union 321 133), (89, .union 321 292), (66, .union 324 78),
  (12, .union 328 14), (55, .union 328 15), (82, .union 352 13), (32, .union 352 69), (8, .union 353 14),
  (24, .union 353 161), (48, .union 385 104), (10, .union 385 140), (45, .union 385 164), (19, .union 385 200),
  (9, .union 385 224), (55, .union 388 140), (12, .union 388 200), (23, .union 388 324), (52, .union 392 133),
  (20, .union 416 37), (36, .union 416 44), (35, .union 416 200), (23, .union 416 392), (14, .union 417 392),
  (45, .union 448 37), (28, .union 448 76), (23, .union 448 328), (18, .union 448 417), (32, .union 449 133),
  (9, .union 480 321), (900, .known 511), (611, .known 510), (800, .known 509), (800, .known 495),
  (700, .fixed 493 true)]

def nineOuterRepairCase90_1 : NineOuterCase nineOuterRepairShape90 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP90_1 (lpPass_from_nineFast nineOuterRepairShape90 (shapeKnown 9 nineOuterRepairShape90)
    (outerFixed nineOuterRepairShape90 493 none) nineOuterRepairLP90_1 nineOuterRepairMask90 nineOuterRepairMask90OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP90_2 : ShapeLPCombo 9 := [
  (3, .score 0), (21, .score 2), (21, .score 3), (14, .score 5), (14, .score 6),
  (14, .score 7), (14, .score 8), (71, .union 133 97), (117, .union 137 37), (20, .union 165 15),
  (60, .union 168 97), (45, .union 193 13), (5, .union 193 37), (26, .union 193 104), (38, .union 197 105),
  (4, .union 224 41), (3, .union 224 100), (42, .union 224 133), (60, .union 224 196), (28, .union 225 104),
  (19, .union 261 97), (118, .union 261 161), (29, .union 265 161), (37, .union 265 193), (34, .union 265 225),
  (11, .union 268 193), (16, .union 289 73), (11, .union 289 140), (20, .union 289 169), (42, .union 289 193),
  (60, .union 289 200), (60, .union 292 164), (4, .union 296 104), (38, .union 297 225), (108, .union 321 14),
  (16, .union 321 37), (25, .union 321 133), (39, .union 324 161), (37, .union 325 265), (1, .union 328 104),
  (56, .union 328 296), (38, .union 329 289), (44, .union 352 15), (65, .union 352 41), (83, .union 353 69),
  (17, .union 353 165), (69, .union 385 41), (55, .union 385 69), (44, .union 385 73), (19, .union 385 324),
  (36, .union 388 97), (21, .union 388 137), (17, .union 389 169), (20, .union 389 193), (38, .union 393 321),
  (11, .union 416 44), (57, .union 416 100), (38, .union 416 201), (3, .union 416 388), (78, .union 417 73),
  (22, .union 417 101), (44, .union 448 13), (2, .union 448 324), (3, .union 448 328), (60, .union 448 392),
  (36, .union 449 15), (11, .union 449 76), (16, .union 449 101), (37, .union 449 293), (900, .known 511),
  (753, .known 510), (800, .known 509), (800, .known 495), (658, .fixed 494 true)]

def nineOuterRepairCase90_2 : NineOuterCase nineOuterRepairShape90 where
  d := 494
  a := none
  proof := .leaf nineOuterRepairLP90_2 (lpPass_from_nineFast nineOuterRepairShape90 (shapeKnown 9 nineOuterRepairShape90)
    (outerFixed nineOuterRepairShape90 494 none) nineOuterRepairLP90_2 nineOuterRepairMask90 nineOuterRepairMask90OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP90_3 : ShapeLPCombo 9 := [
  (11, .score 0), (17, .score 2), (17, .score 3), (14, .score 5), (14, .score 6),
  (14, .score 7), (14, .score 8), (42, .union 37 14), (42, .union 69 14), (3, .union 76 46),
  (67, .union 78 37), (8, .union 137 78), (69, .union 140 100), (75, .union 142 97), (22, .union 164 69),
  (67, .union 164 76), (19, .union 168 100), (72, .union 193 46), (17, .union 193 168), (69, .union 196 44),
  (19, .union 200 97), (25, .union 200 168), (64, .union 224 13), (89, .union 261 104), (25, .union 265 225),
  (31, .union 268 69), (28, .union 270 224), (22, .union 270 265), (108, .union 289 133), (19, .union 289 200),
  (89, .union 292 137), (106, .union 321 161), (3, .union 321 168), (19, .union 321 196), (33, .union 324 97),
  (36, .union 324 265), (11, .union 328 14), (36, .union 328 193), (25, .union 328 200), (17, .union 328 224),
  (83, .union 352 15), (14, .union 352 69), (11, .union 352 137), (22, .union 353 161), (3, .union 353 193),
  (108, .union 385 41), (19, .union 385 324), (89, .union 388 296), (72, .union 392 14), (17, .union 392 15),
  (25, .union 416 168), (19, .union 416 261), (39, .union 416 268), (25, .union 416 270), (25, .union 417 265),
  (108, .union 448 73), (25, .union 449 13), (900, .known 511), (611, .known 510), (800, .known 509),
  (800, .known 495), (450, .fixed 501 true)]

def nineOuterRepairCase90_3 : NineOuterCase nineOuterRepairShape90 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP90_3 (lpPass_from_nineFast nineOuterRepairShape90 (shapeKnown 9 nineOuterRepairShape90)
    (outerFixed nineOuterRepairShape90 501 none) nineOuterRepairLP90_3 nineOuterRepairMask90 nineOuterRepairMask90OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP90_4 : ShapeLPCombo 9 := [
  (4, .score 0), (22, .score 2), (20, .score 3), (14, .score 5), (14, .score 6),
  (14, .score 7), (14, .score 8), (50, .union 41 15), (49, .union 97 14), (32, .union 133 73),
  (57, .union 161 14), (28, .union 161 15), (11, .union 161 44), (6, .union 161 104), (11, .union 161 140),
  (127, .union 193 37), (16, .union 193 169), (27, .union 197 73), (27, .union 200 165), (89, .union 224 41),
  (13, .union 225 15), (1, .union 225 133), (72, .union 261 97), (56, .union 261 161), (118, .union 265 69),
  (21, .union 265 225), (11, .union 268 193), (57, .union 289 100), (16, .union 289 133), (71, .union 289 137),
  (41, .union 289 200), (12, .union 292 225), (27, .union 293 225), (39, .union 296 168), (15, .union 297 97),
  (82, .union 321 13), (41, .union 321 104), (3, .union 321 161), (17, .union 321 169), (18, .union 321 296),
  (23, .union 321 297), (25, .union 324 224), (13, .union 329 97), (46, .union 352 133), (68, .union 352 137),
  (9, .union 353 169), (49, .union 353 196), (41, .union 353 201), (80, .union 385 73), (21, .union 385 104),
  (57, .union 385 164), (27, .union 385 325), (11, .union 392 161), (30, .union 392 193), (26, .union 392 225),
  (36, .union 416 97), (10, .union 416 296), (68, .union 416 328), (2, .union 417 76), (41, .union 417 105),
  (29, .union 417 168), (28, .union 417 329), (34, .union 448 133), (7, .union 448 196), (16, .union 448 292),
  (57, .union 448 388), (9, .union 449 69), (28, .union 449 292), (4, .union 449 297), (32, .union 449 324),
  (27, .union 449 389), (9, .union 480 76), (900, .known 511), (740, .known 510), (800, .known 509),
  (800, .known 495), (647, .fixed 508 true)]

def nineOuterRepairCase90_4 : NineOuterCase nineOuterRepairShape90 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP90_4 (lpPass_from_nineFast nineOuterRepairShape90 (shapeKnown 9 nineOuterRepairShape90)
    (outerFixed nineOuterRepairShape90 508 none) nineOuterRepairLP90_4 nineOuterRepairMask90 nineOuterRepairMask90OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
