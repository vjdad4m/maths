import CardinalityNineOuterRepair131Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP131_12 : ShapeLPCombo 9 := [
  (15, .score 0), (14, .score 1), (10, .score 2), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (20, .union 74 37), (56, .union 75 42), (44, .union 75 46),
  (74, .union 78 43), (68, .union 100 15), (107, .union 133 74), (31, .union 138 37), (73, .union 138 69),
  (36, .union 142 97), (82, .union 161 14), (72, .union 164 78), (26, .union 193 14), (56, .union 193 138),
  (28, .union 202 164), (82, .union 224 11), (105, .union 261 42), (12, .union 261 164), (29, .union 266 69),
  (49, .union 266 100), (117, .union 266 196), (8, .union 267 42), (65, .union 267 46), (28, .union 267 142),
  (100, .union 270 106), (6, .union 270 164), (40, .union 270 202), (36, .union 289 46), (45, .union 289 97),
  (16, .union 292 69), (36, .union 292 138), (32, .union 292 142), (33, .union 292 202), (49, .union 298 139),
  (26, .union 321 43), (56, .union 321 74), (27, .union 324 42), (49, .union 324 142), (100, .union 330 170),
  (31, .union 352 11), (51, .union 352 298), (40, .union 385 14), (41, .union 385 324), (67, .union 388 37),
  (51, .union 388 139), (78, .union 394 15), (12, .union 394 74), (10, .union 394 133), (82, .union 416 14),
  (82, .union 448 11), (124, .union 485 7), (223, .union 485 13), (89, .union 485 35), (124, .union 485 38),
  (9, .union 485 39), (188, .union 485 41), (223, .union 485 44), (136, .union 485 45), (89, .union 485 67),
  (124, .union 485 70), (9, .union 485 71), (188, .union 485 73), (223, .union 485 76), (136, .union 485 77),
  (89, .union 485 98), (9, .union 485 102), (188, .union 485 104), (91, .union 485 105), (136, .union 485 108),
  (89, .union 485 131), (124, .union 485 134), (9, .union 485 135), (188, .union 485 137), (223, .union 485 140),
  (136, .union 485 141), (89, .union 485 162), (9, .union 485 166), (188, .union 485 168), (91, .union 485 169),
  (136, .union 485 172), (89, .union 485 194), (9, .union 485 198), (188, .union 485 200), (91, .union 485 201),
  (136, .union 485 204), (91, .union 485 232), (89, .union 485 259), (124, .union 485 262), (9, .union 485 263),
  (188, .union 485 265), (223, .union 485 268), (136, .union 485 269), (89, .union 485 290), (9, .union 485 294),
  (188, .union 485 296), (91, .union 485 297), (136, .union 485 300), (89, .union 485 322), (9, .union 485 326),
  (188, .union 485 328), (91, .union 485 329), (136, .union 485 332), (91, .union 485 360), (89, .union 485 386),
  (9, .union 485 390), (188, .union 485 392), (91, .union 485 393), (136, .union 485 396), (91, .union 485 424),
  (91, .union 485 456), (900, .known 511), (542, .known 510), (560, .known 509), (628, .known 507),
  (800, .known 503), (800, .known 495), (901, .fixed 487 false), (4780, .fixed 493 false), (548, .fixed 499 true),
  (7285, .fixed 485 true)]

def nineOuterRepairCase131_12 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 485)
  proof := .leaf nineOuterRepairLP131_12 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 485)) nineOuterRepairLP131_12 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_13 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (6, .score 2), (3, .score 3), (18, .score 5),
  (18, .score 6), (18, .score 7), (18, .score 8), (15, .union 75 39), (25, .union 76 39),
  (14, .union 100 7), (64, .union 100 39), (44, .union 104 11), (100, .union 108 15), (28, .union 131 44),
  (104, .union 131 76), (16, .union 139 35), (5, .union 139 44), (2, .union 140 35), (83, .union 140 47),
  (44, .union 140 104), (23, .union 164 67), (83, .union 164 79), (22, .union 172 15), (38, .union 172 75),
  (40, .union 172 76), (78, .union 196 7), (3, .union 196 164), (44, .union 200 11), (87, .union 200 35),
  (37, .union 204 15), (29, .union 224 196), (8, .union 259 76), (127, .union 259 168), (58, .union 263 71),
  (44, .union 263 104), (3, .union 263 131), (13, .union 267 44), (18, .union 267 71), (8, .union 267 143),
  (63, .union 267 204), (30, .union 268 35), (79, .union 268 75), (104, .union 268 135), (31, .union 271 43),
  (36, .union 271 76), (49, .union 292 7), (29, .union 292 71), (32, .union 292 100), (44, .union 296 11),
  (83, .union 296 139), (4, .union 296 168), (67, .union 300 15), (33, .union 300 143), (83, .union 324 140),
  (27, .union 324 143), (44, .union 328 11), (1, .union 328 43), (71, .union 328 44), (15, .union 328 143),
  (100, .union 332 43), (16, .union 352 11), (12, .union 352 44), (75, .union 388 7), (11, .union 388 15),
  (24, .union 388 67), (44, .union 392 11), (87, .union 392 67), (83, .union 396 44), (17, .union 396 271),
  (29, .union 416 139), (29, .union 448 267), (266, .union 492 13), (266, .union 492 14), (163, .union 492 37),
  (163, .union 492 38), (184, .union 492 41), (184, .union 492 42), (168, .union 492 45), (168, .union 492 46),
  (163, .union 492 69), (163, .union 492 70), (184, .union 492 73), (184, .union 492 74), (168, .union 492 77),
  (168, .union 492 78), (82, .union 492 97), (82, .union 492 98), (36, .union 492 101), (36, .union 492 102),
  (64, .union 492 105), (64, .union 492 106), (163, .union 492 133), (163, .union 492 134), (184, .union 492 137),
  (184, .union 492 138), (168, .union 492 141), (168, .union 492 142), (82, .union 492 161), (82, .union 492 162),
  (36, .union 492 165), (36, .union 492 166), (64, .union 492 169), (64, .union 492 170), (82, .union 492 193),
  (82, .union 492 194), (36, .union 492 197), (36, .union 492 198), (64, .union 492 201), (64, .union 492 202),
  (163, .union 492 261), (163, .union 492 262), (184, .union 492 265), (184, .union 492 266), (168, .union 492 269),
  (168, .union 492 270), (82, .union 492 289), (82, .union 492 290), (36, .union 492 293), (36, .union 492 294),
  (64, .union 492 297), (64, .union 492 298), (82, .union 492 321), (82, .union 492 322), (36, .union 492 325),
  (36, .union 492 326), (64, .union 492 329), (64, .union 492 330), (82, .union 492 385), (82, .union 492 386),
  (36, .union 492 389), (36, .union 492 390), (64, .union 492 393), (64, .union 492 394), (900, .known 511),
  (628, .known 510), (628, .known 509), (697, .known 507), (749, .known 503), (800, .known 495),
  (2871, .fixed 493 false), (2871, .fixed 494 false), (564, .fixed 499 true), (7176, .fixed 492 true)]

def nineOuterRepairCase131_13 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 492)
  proof := .leaf nineOuterRepairLP131_13 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 492)) nineOuterRepairLP131_13 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_14 : ShapeLPCombo 9 := [
  (15, .score 0), (15, .score 1), (11, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (11, .union 35 14), (89, .union 67 41), (11, .union 73 14),
  (70, .union 73 35), (32, .union 73 46), (15, .union 74 41), (44, .union 77 46), (11, .union 100 14),
  (11, .union 100 41), (22, .union 131 42), (89, .union 135 77), (38, .union 137 42), (77, .union 137 74),
  (11, .union 141 135), (7, .union 142 35), (11, .union 164 13), (11, .union 164 42), (44, .union 164 78),
  (11, .union 196 13), (87, .union 196 15), (52, .union 196 131), (11, .union 196 138), (1, .union 224 73),
  (88, .union 224 138), (60, .union 228 45), (19, .union 228 142), (67, .union 259 100), (15, .union 259 131),
  (7, .union 259 142), (11, .union 263 14), (89, .union 263 78), (36, .union 265 100), (79, .union 265 164),
  (68, .union 266 100), (47, .union 266 164), (33, .union 269 42), (100, .union 269 71), (73, .union 270 45),
  (60, .union 270 141), (52, .union 292 7), (11, .union 292 13), (11, .union 292 42), (16, .union 292 138),
  (51, .union 292 141), (31, .union 292 196), (20, .union 292 228), (52, .union 324 7), (11, .union 324 14),
  (100, .union 324 39), (30, .union 324 46), (89, .union 352 13), (14, .union 356 7), (59, .union 356 13),
  (27, .union 356 46), (115, .union 388 11), (11, .union 388 14), (33, .union 388 15), (23, .union 388 74),
  (11, .union 388 141), (37, .union 416 13), (52, .union 416 14), (100, .union 420 14), (75, .union 448 7),
  (14, .union 448 15), (100, .union 452 142), (193, .union 500 37), (193, .union 500 38), (219, .union 500 44),
  (193, .union 500 69), (193, .union 500 70), (219, .union 500 76), (89, .union 500 97), (89, .union 500 98),
  (100, .union 500 101), (100, .union 500 102), (115, .union 500 104), (133, .union 500 108), (193, .union 500 133),
  (193, .union 500 134), (219, .union 500 140), (89, .union 500 161), (89, .union 500 162), (100, .union 500 165),
  (100, .union 500 166), (115, .union 500 168), (133, .union 500 172), (89, .union 500 193), (89, .union 500 194),
  (100, .union 500 197), (100, .union 500 198), (115, .union 500 200), (133, .union 500 204), (193, .union 500 261),
  (193, .union 500 262), (219, .union 500 268), (89, .union 500 289), (89, .union 500 290), (100, .union 500 293),
  (100, .union 500 294), (115, .union 500 296), (133, .union 500 300), (89, .union 500 321), (89, .union 500 322),
  (100, .union 500 325), (100, .union 500 326), (115, .union 500 328), (133, .union 500 332), (89, .union 500 385),
  (89, .union 500 386), (100, .union 500 389), (100, .union 500 390), (115, .union 500 392), (133, .union 500 396),
  (900, .known 511), (548, .known 510), (548, .known 509), (800, .known 507), (611, .known 503),
  (800, .known 495), (533, .fixed 499 true), (1593, .fixed 501 false), (1593, .fixed 502 false), (2107, .fixed 508 false),
  (6241, .fixed 500 true)]

def nineOuterRepairCase131_14 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 500)
  proof := .leaf nineOuterRepairLP131_14 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 500)) nineOuterRepairLP131_14 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
