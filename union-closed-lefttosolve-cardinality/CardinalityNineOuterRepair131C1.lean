import CardinalityNineOuterRepair131Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP131_6 : ShapeLPCombo 9 := [
  (15, .score 0), (14, .score 2), (10, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (69, .union 70 41), (11, .union 71 38), (81, .union 78 39),
  (56, .union 97 14), (26, .union 97 38), (19, .union 102 39), (74, .union 134 104), (81, .union 135 102),
  (15, .union 161 46), (58, .union 161 70), (9, .union 161 135), (10, .union 168 135), (26, .union 193 14),
  (56, .union 193 134), (65, .union 198 15), (30, .union 198 46), (46, .union 200 38), (25, .union 224 73),
  (57, .union 224 142), (48, .union 262 41), (117, .union 262 137), (24, .union 262 168), (5, .union 262 198),
  (89, .union 263 142), (87, .union 265 38), (30, .union 265 200), (89, .union 270 71), (57, .union 270 168),
  (56, .union 289 7), (26, .union 289 70), (59, .union 294 15), (42, .union 296 70), (64, .union 296 78),
  (11, .union 296 263), (41, .union 321 200), (41, .union 321 294), (100, .union 326 166), (117, .union 328 7),
  (82, .union 352 14), (5, .union 385 7), (50, .union 385 134), (26, .union 385 168), (100, .union 390 46),
  (25, .union 392 38), (92, .union 392 73), (17, .union 416 7), (21, .union 416 15), (44, .union 416 104),
  (66, .union 448 14), (16, .union 448 134), (223, .union 489 11), (124, .union 489 13), (188, .union 489 35),
  (89, .union 489 37), (223, .union 489 42), (136, .union 489 43), (124, .union 489 44), (9, .union 489 45),
  (188, .union 489 67), (89, .union 489 69), (223, .union 489 74), (136, .union 489 75), (124, .union 489 76),
  (9, .union 489 77), (188, .union 489 98), (91, .union 489 99), (89, .union 489 100), (136, .union 489 106),
  (9, .union 489 108), (188, .union 489 131), (89, .union 489 133), (223, .union 489 138), (136, .union 489 139),
  (124, .union 489 140), (9, .union 489 141), (188, .union 489 162), (91, .union 489 163), (89, .union 489 164),
  (136, .union 489 170), (9, .union 489 172), (188, .union 489 194), (91, .union 489 195), (89, .union 489 196),
  (136, .union 489 202), (9, .union 489 204), (91, .union 489 226), (188, .union 489 259), (89, .union 489 261),
  (223, .union 489 266), (136, .union 489 267), (124, .union 489 268), (9, .union 489 269), (188, .union 489 290),
  (91, .union 489 291), (89, .union 489 292), (136, .union 489 298), (9, .union 489 300), (188, .union 489 322),
  (91, .union 489 323), (89, .union 489 324), (136, .union 489 330), (9, .union 489 332), (91, .union 489 354),
  (188, .union 489 386), (91, .union 489 387), (89, .union 489 388), (136, .union 489 394), (9, .union 489 396),
  (91, .union 489 418), (91, .union 489 450), (900, .known 511), (542, .known 510), (800, .known 509),
  (560, .known 507), (628, .known 503), (800, .known 495), (548, .fixed 487 true), (4780, .fixed 491 false),
  (901, .fixed 493 false), (7285, .fixed 489 true)]

def nineOuterRepairCase131_6 : NineOuterCase nineOuterRepairShape131 where
  d := 487
  a := (some 489)
  proof := .leaf nineOuterRepairLP131_6 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 487 (some 489)) nineOuterRepairLP131_6 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_7 : ShapeLPCombo 9 := [
  (3, .score 0), (14, .score 1), (14, .score 2), (13, .score 3), (14, .score 5),
  (14, .score 6), (14, .score 7), (13, .score 8), (44, .union 70 15), (8, .union 70 38),
  (52, .union 70 42), (42, .union 71 43), (39, .union 74 44), (51, .union 76 42), (17, .union 77 38),
  (54, .union 97 7), (44, .union 97 11), (33, .union 134 44), (71, .union 134 74), (17, .union 139 7),
  (44, .union 161 13), (9, .union 161 76), (18, .union 161 135), (44, .union 193 13), (7, .union 193 42),
  (47, .union 193 43), (50, .union 193 71), (65, .union 224 13), (39, .union 224 140), (110, .union 262 161),
  (70, .union 263 75), (79, .union 266 38), (38, .union 266 44), (100, .union 267 141), (83, .union 268 97),
  (33, .union 268 193), (74, .union 269 135), (8, .union 270 77), (56, .union 289 15), (11, .union 289 43),
  (50, .union 289 76), (71, .union 289 140), (8, .union 298 225), (8, .union 300 225), (34, .union 321 11),
  (110, .union 321 14), (9, .union 321 263), (34, .union 321 269), (8, .union 330 225), (8, .union 332 225),
  (1, .union 352 7), (109, .union 352 11), (100, .union 353 45), (34, .union 385 13), (75, .union 385 77),
  (34, .union 385 139), (44, .union 385 225), (8, .union 394 225), (8, .union 396 225), (110, .union 416 138),
  (92, .union 417 39), (8, .union 417 139), (110, .union 448 7), (30, .union 449 75), (41, .union 449 139),
  (21, .union 449 263), (8, .union 449 267), (181, .union 497 35), (181, .union 497 37), (188, .union 497 41),
  (181, .union 497 67), (181, .union 497 69), (188, .union 497 73), (104, .union 497 98), (92, .union 497 99),
  (104, .union 497 100), (92, .union 497 101), (110, .union 497 104), (100, .union 497 105), (181, .union 497 131),
  (181, .union 497 133), (188, .union 497 137), (104, .union 497 162), (92, .union 497 163), (104, .union 497 164),
  (92, .union 497 165), (110, .union 497 168), (100, .union 497 169), (104, .union 497 194), (92, .union 497 195),
  (104, .union 497 196), (92, .union 497 197), (110, .union 497 200), (100, .union 497 201), (188, .union 497 259),
  (188, .union 497 261), (194, .union 497 265), (110, .union 497 290), (100, .union 497 291), (110, .union 497 292),
  (100, .union 497 293), (116, .union 497 296), (108, .union 497 297), (110, .union 497 322), (100, .union 497 323),
  (110, .union 497 324), (100, .union 497 325), (116, .union 497 328), (108, .union 497 329), (8, .union 497 360),
  (110, .union 497 386), (100, .union 497 387), (110, .union 497 388), (100, .union 497 389), (116, .union 497 392),
  (108, .union 497 393), (8, .union 497 424), (8, .union 497 456), (900, .known 511), (749, .known 510),
  (560, .known 509), (560, .known 507), (575, .known 503), (800, .known 495), (502, .fixed 487 true),
  (1659, .fixed 499 false), (1659, .fixed 501 false), (1806, .fixed 505 false), (6041, .fixed 497 true)]

def nineOuterRepairCase131_7 : NineOuterCase nineOuterRepairShape131 where
  d := 487
  a := (some 497)
  proof := .leaf nineOuterRepairLP131_7 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 487 (some 497)) nineOuterRepairLP131_7 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_8 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (3, .score 3), (14, .score 5),
  (14, .score 6), (14, .score 7), (14, .score 8), (42, .union 67 13), (42, .union 104 14),
  (42, .union 104 67), (42, .union 104 69), (47, .union 131 69), (108, .union 133 70), (31, .union 134 104),
  (100, .union 139 77), (100, .union 141 75), (42, .union 168 13), (42, .union 168 14), (61, .union 168 15),
  (42, .union 168 35), (42, .union 200 11), (42, .union 200 14), (61, .union 200 37), (42, .union 224 134),
  (100, .union 232 45), (22, .union 259 37), (19, .union 259 69), (67, .union 259 224), (31, .union 261 104),
  (36, .union 261 134), (25, .union 262 37), (100, .union 267 142), (100, .union 270 43), (42, .union 296 11),
  (61, .union 296 131), (42, .union 296 261), (42, .union 296 262), (11, .union 328 7), (67, .union 328 35),
  (108, .union 328 38), (103, .union 352 13), (6, .union 352 14), (100, .union 360 78), (97, .union 392 7),
  (42, .union 392 11), (6, .union 392 15), (42, .union 392 262), (56, .union 416 14), (11, .union 416 15),
  (42, .union 416 200), (100, .union 424 46), (61, .union 448 11), (22, .union 448 15), (25, .union 448 67),
  (100, .union 456 269), (186, .union 504 41), (186, .union 504 42), (186, .union 504 44), (186, .union 504 73),
  (186, .union 504 74), (186, .union 504 76), (108, .union 504 97), (108, .union 504 98), (108, .union 504 100),
  (100, .union 504 105), (100, .union 504 106), (100, .union 504 108), (186, .union 504 137), (186, .union 504 138),
  (186, .union 504 140), (108, .union 504 161), (108, .union 504 162), (108, .union 504 164), (100, .union 504 169),
  (100, .union 504 170), (100, .union 504 172), (108, .union 504 193), (108, .union 504 194), (108, .union 504 196),
  (100, .union 504 201), (100, .union 504 202), (100, .union 504 204), (186, .union 504 265), (186, .union 504 266),
  (186, .union 504 268), (108, .union 504 289), (108, .union 504 290), (108, .union 504 292), (100, .union 504 297),
  (100, .union 504 298), (100, .union 504 300), (108, .union 504 321), (108, .union 504 322), (108, .union 504 324),
  (100, .union 504 329), (100, .union 504 330), (100, .union 504 332), (108, .union 504 385), (108, .union 504 386),
  (108, .union 504 388), (100, .union 504 393), (100, .union 504 394), (100, .union 504 396), (900, .known 511),
  (564, .known 510), (564, .known 509), (564, .known 507), (753, .known 503), (800, .known 495),
  (658, .fixed 487 true), (1711, .fixed 505 false), (1711, .fixed 506 false), (1711, .fixed 508 false), (6042, .fixed 504 true)]

def nineOuterRepairCase131_8 : NineOuterCase nineOuterRepairShape131 where
  d := 487
  a := (some 504)
  proof := .leaf nineOuterRepairLP131_8 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 487 (some 504)) nineOuterRepairLP131_8 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_9 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (10, .score 2), (10, .score 3), (17, .score 5),
  (16, .score 6), (10, .score 7), (12, .score 8), (75, .union 35 13), (70, .union 67 14),
  (46, .union 67 37), (24, .union 69 38), (72, .union 69 41), (75, .union 70 37), (55, .union 70 42),
  (63, .union 73 42), (51, .union 73 44), (82, .union 97 74), (67, .union 100 14), (160, .union 131 111),
  (174, .union 133 111), (174, .union 134 111), (100, .union 135 111), (174, .union 137 111), (174, .union 138 111),
  (100, .union 139 111), (188, .union 140 111), (118, .union 141 111), (118, .union 142 111), (126, .union 161 111),
  (126, .union 162 111), (39, .union 163 111), (140, .union 164 111), (57, .union 165 111), (57, .union 166 111),
  (140, .union 168 111), (57, .union 169 111), (57, .union 170 111), (75, .union 172 111), (129, .union 193 111),
  (129, .union 194 111), (43, .union 195 111), (144, .union 196 111), (61, .union 197 111), (61, .union 198 111),
  (144, .union 200 111), (61, .union 201 111), (61, .union 202 111), (79, .union 204 111), (96, .union 224 111),
  (18, .union 228 111), (18, .union 232 111), (145, .union 259 111), (160, .union 261 111), (160, .union 262 111),
  (82, .union 263 111), (160, .union 265 111), (160, .union 266 111), (82, .union 267 111), (174, .union 268 111),
  (100, .union 269 111), (100, .union 270 111), (112, .union 289 111), (112, .union 290 111), (21, .union 291 111),
  (126, .union 292 111), (39, .union 293 111), (39, .union 294 111), (126, .union 296 111), (39, .union 297 111),
  (39, .union 298 111), (57, .union 300 111), (115, .union 321 111), (115, .union 322 111), (25, .union 323 111),
  (129, .union 324 111), (43, .union 325 111), (43, .union 326 111), (129, .union 328 111), (43, .union 329 111),
  (43, .union 330 111), (61, .union 332 111), (82, .union 352 111), (22, .union 385 7), (90, .union 385 44),
  (48, .union 385 74), (78, .union 386 76), (82, .union 386 98), (39, .union 387 39), (75, .union 388 38),
  (47, .union 388 76), (29, .union 388 100), (23, .union 388 104), (89, .union 389 15), (11, .union 389 77),
  (17, .union 390 35), (9, .union 390 42), (26, .union 390 46), (48, .union 390 78), (64, .union 392 7),
  (54, .union 392 41), (56, .union 392 104), (34, .union 393 69), (16, .union 393 73), (50, .union 393 77),
  (27, .union 394 38), (39, .union 394 43), (14, .union 394 78), (14, .union 396 11), (57, .union 396 45),
  (29, .union 396 46), (18, .union 396 108), (126, .union 416 11), (19, .union 417 11), (20, .union 417 35),
  (37, .union 418 14), (2, .union 418 46), (11, .union 420 15), (43, .union 420 387), (2, .union 420 394),
  (19, .union 424 76), (74, .union 448 7), (56, .union 448 13), (43, .union 449 75), (43, .union 450 13),
  (43, .union 452 71), (18, .union 452 394), (6, .union 456 37), (17, .union 456 104), (38, .union 456 424),
  (900, .known 511), (594, .known 510), (594, .known 509), (628, .known 507), (628, .known 503),
  (800, .known 495), (2881, .fixed 239 false), (2311, .fixed 367 false), (397, .fixed 499 true), (6570, .fixed 111 true)]

def nineOuterRepairCase131_9 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 111)
  proof := .leaf nineOuterRepairLP131_9 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 111)) nineOuterRepairLP131_9 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_10 : ShapeLPCombo 9 := [
  (14, .score 0), (15, .score 1), (10, .score 2), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (42, .union 97 7), (46, .union 97 70), (65, .union 98 69),
  (39, .union 131 69), (12, .union 133 38), (17, .union 134 98), (89, .union 161 100), (36, .union 162 35),
  (45, .union 162 70), (36, .union 224 193), (195, .union 231 11), (230, .union 231 13), (223, .union 231 14),
  (145, .union 231 15), (195, .union 231 41), (188, .union 231 42), (100, .union 231 43), (223, .union 231 44),
  (145, .union 231 45), (136, .union 231 46), (195, .union 231 73), (188, .union 231 74), (100, .union 231 75),
  (223, .union 231 76), (145, .union 231 77), (136, .union 231 78), (188, .union 231 104), (100, .union 231 105),
  (91, .union 231 106), (136, .union 231 108), (195, .union 231 137), (188, .union 231 138), (100, .union 231 139),
  (223, .union 231 140), (145, .union 231 141), (136, .union 231 142), (188, .union 231 168), (100, .union 231 169),
  (91, .union 231 170), (136, .union 231 172), (188, .union 231 200), (100, .union 231 201), (91, .union 231 202),
  (136, .union 231 204), (91, .union 232 231), (89, .union 259 231), (124, .union 261 231), (117, .union 262 231),
  (9, .union 263 231), (101, .union 265 134), (94, .union 265 196), (51, .union 266 193), (15, .union 266 196),
  (45, .union 266 224), (53, .union 268 35), (11, .union 268 38), (11, .union 268 100), (9, .union 268 101),
  (50, .union 268 131), (82, .union 268 194), (8, .union 268 196), (89, .union 269 67), (9, .union 269 71),
  (17, .union 269 100), (20, .union 270 69), (89, .union 289 231), (82, .union 290 231), (117, .union 292 231),
  (9, .union 293 231), (1, .union 296 70), (82, .union 296 133), (9, .union 296 135), (2, .union 296 193),
  (3, .union 297 38), (46, .union 297 266), (9, .union 297 267), (89, .union 321 231), (82, .union 322 231),
  (117, .union 324 231), (9, .union 325 231), (51, .union 328 38), (11, .union 328 70), (117, .union 328 164),
  (9, .union 328 165), (28, .union 329 296), (91, .union 330 300), (30, .union 332 133), (42, .union 332 297),
  (49, .union 332 298), (82, .union 352 231), (91, .union 360 267), (89, .union 385 231), (82, .union 386 231),
  (117, .union 388 231), (9, .union 389 231), (124, .union 392 37), (41, .union 392 38), (9, .union 392 39),
  (14, .union 392 70), (19, .union 393 266), (25, .union 393 270), (56, .union 393 296), (30, .union 394 269),
  (45, .union 394 300), (15, .union 394 332), (11, .union 396 266), (11, .union 396 296), (42, .union 396 298),
  (72, .union 396 329), (82, .union 416 231), (91, .union 424 270), (82, .union 448 231), (82, .union 456 7),
  (9, .union 456 197), (900, .known 511), (560, .known 510), (542, .known 509), (628, .known 507),
  (800, .known 503), (800, .known 495), (4921, .fixed 239 false), (776, .fixed 487 false), (548, .fixed 499 true),
  (7273, .fixed 231 true)]

def nineOuterRepairCase131_10 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 231)
  proof := .leaf nineOuterRepairLP131_10 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 231)) nineOuterRepairLP131_10 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_11 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 2), (9, .score 3), (18, .score 5), (18, .score 6),
  (18, .score 7), (18, .score 8), (113, .union 69 41), (46, .union 133 44), (89, .union 133 73),
  (18, .union 140 37), (25, .union 141 77), (49, .union 161 13), (257, .union 237 7), (263, .union 237 11),
  (264, .union 237 14), (233, .union 237 15), (205, .union 237 35), (206, .union 237 38), (158, .union 237 39),
  (212, .union 237 42), (166, .union 237 43), (167, .union 237 46), (80, .union 237 47), (205, .union 237 67),
  (206, .union 237 70), (158, .union 237 71), (212, .union 237 74), (166, .union 237 75), (167, .union 237 78),
  (80, .union 237 79), (154, .union 237 98), (91, .union 237 99), (93, .union 237 102), (100, .union 237 106),
  (205, .union 237 131), (206, .union 237 134), (158, .union 237 135), (212, .union 237 138), (166, .union 237 139),
  (167, .union 237 142), (80, .union 237 143), (154, .union 237 162), (91, .union 237 163), (93, .union 237 166),
  (100, .union 237 170), (154, .union 237 194), (91, .union 237 195), (93, .union 237 198), (100, .union 237 202),
  (25, .union 237 226), (11, .union 259 37), (2, .union 259 73), (70, .union 259 104), (7, .union 259 105),
  (83, .union 259 196), (31, .union 259 224), (134, .union 261 237), (24, .union 262 168), (82, .union 262 193),
  (89, .union 262 200), (8, .union 263 69), (41, .union 263 77), (24, .union 263 100), (32, .union 263 164),
  (140, .union 265 237), (60, .union 266 100), (33, .union 266 161), (35, .union 266 164), (64, .union 266 168),
  (9, .union 266 172), (9, .union 266 204), (63, .union 267 97), (19, .union 267 104), (2, .union 267 137),
  (56, .union 267 140), (141, .union 268 237), (75, .union 269 237), (87, .union 270 137), (16, .union 270 164),
  (12, .union 271 69), (19, .union 271 97), (9, .union 271 108), (7, .union 271 169), (7, .union 271 201),
  (82, .union 289 237), (143, .union 290 13), (9, .union 290 77), (2, .union 290 137), (2, .union 291 266),
  (83, .union 292 237), (89, .union 296 237), (7, .union 297 237), (67, .union 298 140), (21, .union 298 141),
  (9, .union 300 237), (82, .union 321 237), (96, .union 322 44), (58, .union 322 45), (27, .union 323 41),
  (64, .union 323 270), (83, .union 324 237), (49, .union 326 137), (29, .union 326 141), (3, .union 326 263),
  (12, .union 326 298), (89, .union 328 237), (7, .union 329 237), (26, .union 330 263), (70, .union 330 294),
  (9, .union 332 237), (31, .union 352 237), (25, .union 354 267), (82, .union 385 237), (105, .union 386 37),
  (49, .union 386 73), (80, .union 387 76), (11, .union 387 262), (83, .union 388 237), (89, .union 390 291),
  (4, .union 390 330), (89, .union 392 237), (7, .union 393 237), (16, .union 394 45), (61, .union 394 76),
  (22, .union 394 294), (9, .union 396 237), (31, .union 416 237), (25, .union 418 263), (31, .union 448 237),
  (25, .union 450 271), (900, .known 511), (625, .known 510), (800, .known 509), (628, .known 507),
  (642, .known 503), (800, .known 495), (5501, .fixed 239 false), (693, .fixed 493 false), (409, .fixed 499 true),
  (7703, .fixed 237 true)]

def nineOuterRepairCase131_11 : NineOuterCase nineOuterRepairShape131 where
  d := 499
  a := (some 237)
  proof := .leaf nineOuterRepairLP131_11 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 499 (some 237)) nineOuterRepairLP131_11 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
