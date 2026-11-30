import CardinalityNineOuterRepair131Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP131_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (22, .score 5),
  (11, .score 6), (11, .score 7), (11, .score 8), (89, .union 35 13), (44, .union 37 14),
  (11, .union 193 7), (11, .union 194 14), (89, .union 194 44), (74, .union 196 11), (70, .union 200 7),
  (11, .union 201 11), (11, .union 201 13), (22, .union 201 14), (44, .union 259 37), (44, .union 259 41),
  (11, .union 259 193), (22, .union 259 200), (44, .union 261 41), (63, .union 261 200), (59, .union 261 202),
  (11, .union 262 13), (67, .union 262 193), (4, .union 262 198), (44, .union 262 201), (41, .union 262 202),
  (100, .union 263 195), (89, .union 265 42), (26, .union 265 194), (11, .union 265 201), (89, .union 266 38),
  (26, .union 266 224), (15, .union 267 197), (48, .union 268 193), (11, .union 268 200), (63, .union 268 224),
  (4, .union 269 193), (96, .union 269 198), (26, .union 270 193), (74, .union 270 197), (41, .union 289 194),
  (4, .union 289 196), (44, .union 289 268), (44, .union 290 7), (44, .union 290 14), (4, .union 292 13),
  (44, .union 292 259), (41, .union 292 265), (89, .union 296 196), (167, .union 303 67), (167, .union 303 69),
  (167, .union 303 70), (100, .union 303 71), (167, .union 303 73), (167, .union 303 74), (100, .union 303 75),
  (167, .union 303 76), (100, .union 303 77), (100, .union 303 78), (89, .union 303 97), (89, .union 303 98),
  (89, .union 303 100), (89, .union 303 104), (167, .union 303 131), (167, .union 303 133), (167, .union 303 134),
  (100, .union 303 135), (167, .union 303 137), (167, .union 303 138), (100, .union 303 139), (167, .union 303 140),
  (100, .union 303 141), (100, .union 303 142), (89, .union 303 161), (89, .union 303 162), (89, .union 303 164),
  (89, .union 303 168), (167, .union 321 303), (167, .union 322 303), (100, .union 323 303), (167, .union 324 303),
  (100, .union 325 303), (100, .union 326 303), (167, .union 328 303), (100, .union 329 303), (100, .union 330 303),
  (100, .union 332 303), (89, .union 352 303), (167, .union 385 303), (167, .union 386 303), (100, .union 387 303),
  (167, .union 388 303), (100, .union 389 303), (100, .union 390 303), (167, .union 392 303), (100, .union 393 303),
  (100, .union 394 303), (100, .union 396 303), (89, .union 416 303), (78, .union 448 11), (52, .union 448 13),
  (26, .union 448 14), (11, .union 448 266), (19, .union 449 14), (41, .union 449 15), (41, .union 449 266),
  (100, .union 450 204), (4, .union 452 11), (11, .union 452 197), (85, .union 452 267), (41, .union 456 7),
  (59, .union 456 15), (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507),
  (611, .known 503), (800, .known 495), (533, .fixed 239 true), (2578, .fixed 367 false), (2578, .fixed 431 false),
  (196, .fixed 463 false), (6533, .fixed 303 true)]

def nineOuterRepairCase131_0 : NineOuterCase nineOuterRepairShape131 where
  d := 239
  a := (some 303)
  proof := .leaf nineOuterRepairLP131_0 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 239 (some 303)) nineOuterRepairLP131_0 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_1 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (15, .score 5), (15, .score 6),
  (16, .score 7), (14, .score 8), (107, .union 70 35), (19, .union 137 38), (10, .union 137 67),
  (49, .union 137 98), (50, .union 138 98), (39, .union 140 38), (97, .union 140 67), (78, .union 200 7),
  (49, .union 204 38), (28, .union 204 138), (13, .union 232 141), (28, .union 232 142), (50, .union 232 169),
  (90, .union 259 97), (23, .union 259 204), (86, .union 261 138), (28, .union 261 140), (86, .union 262 137),
  (28, .union 262 138), (9, .union 263 137), (107, .union 289 200), (79, .union 290 100), (28, .union 290 140),
  (36, .union 292 7), (58, .union 292 202), (107, .union 321 168), (27, .union 322 69), (78, .union 322 168),
  (2, .union 322 201), (107, .union 324 37), (19, .union 352 137), (81, .union 352 142), (209, .union 359 11),
  (209, .union 359 13), (209, .union 359 14), (132, .union 359 15), (202, .union 359 41), (202, .union 359 42),
  (123, .union 359 43), (202, .union 359 44), (123, .union 359 45), (123, .union 359 46), (202, .union 359 73),
  (202, .union 359 74), (123, .union 359 75), (202, .union 359 76), (123, .union 359 77), (123, .union 359 78),
  (195, .union 359 104), (114, .union 359 105), (114, .union 359 106), (114, .union 359 108), (96, .union 359 131),
  (96, .union 359 133), (96, .union 359 134), (89, .union 359 161), (89, .union 359 162), (89, .union 359 164),
  (89, .union 359 193), (89, .union 359 194), (89, .union 359 196), (82, .union 359 224), (209, .union 359 265),
  (209, .union 359 266), (132, .union 359 267), (209, .union 359 268), (132, .union 359 269), (132, .union 359 270),
  (202, .union 359 296), (123, .union 359 297), (123, .union 359 298), (123, .union 359 300), (202, .union 359 328),
  (123, .union 359 329), (123, .union 359 330), (123, .union 359 332), (114, .union 360 359), (96, .union 385 359),
  (96, .union 386 359), (96, .union 388 359), (80, .union 392 69), (21, .union 392 100), (39, .union 392 169),
  (39, .union 392 170), (13, .union 392 292), (9, .union 393 97), (100, .union 393 172), (11, .union 394 169),
  (98, .union 394 201), (9, .union 396 139), (58, .union 396 170), (42, .union 396 202), (89, .union 416 359),
  (100, .union 424 139), (89, .union 448 359), (96, .union 456 141), (4, .union 456 170), (900, .known 511),
  (568, .known 510), (568, .known 509), (568, .known 507), (800, .known 503), (800, .known 495),
  (495, .fixed 239 true), (5063, .fixed 367 false), (669, .fixed 487 false), (7279, .fixed 359 true)]

def nineOuterRepairCase131_1 : NineOuterCase nineOuterRepairShape131 where
  d := 239
  a := (some 359)
  proof := .leaf nineOuterRepairLP131_1 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 239 (some 359)) nineOuterRepairLP131_1 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_2 : ShapeLPCombo 9 := [
  (11, .score 0), (10, .score 1), (11, .score 2), (5, .score 3), (17, .score 5),
  (17, .score 6), (17, .score 7), (11, .score 8), (4, .union 67 46), (72, .union 76 46),
  (66, .union 78 45), (82, .union 97 14), (83, .union 98 15), (30, .union 140 35), (28, .union 140 77),
  (25, .union 162 13), (62, .union 162 14), (72, .union 194 14), (36, .union 224 13), (110, .union 259 44),
  (21, .union 259 161), (47, .union 259 193), (70, .union 268 67), (82, .union 268 131), (35, .union 268 193),
  (15, .union 268 194), (8, .union 269 77), (61, .union 269 161), (41, .union 269 204), (4, .union 270 98),
  (30, .union 271 108), (41, .union 271 172), (51, .union 289 131), (39, .union 290 13), (93, .union 290 76),
  (59, .union 291 67), (41, .union 300 78), (51, .union 300 140), (8, .union 300 269), (44, .union 321 35),
  (56, .union 321 140), (21, .union 321 270), (6, .union 321 289), (2, .union 322 44), (71, .union 322 141),
  (36, .union 322 142), (1, .union 322 289), (59, .union 323 270), (29, .union 332 141), (71, .union 332 142),
  (82, .union 352 270), (52, .union 385 44), (34, .union 385 45), (11, .union 385 108), (8, .union 385 268),
  (22, .union 385 322), (68, .union 386 13), (64, .union 386 77), (59, .union 387 35), (31, .union 396 46),
  (69, .union 396 289), (82, .union 416 15), (41, .union 448 13), (40, .union 448 269), (178, .union 483 7),
  (215, .union 483 11), (127, .union 483 37), (132, .union 483 38), (59, .union 483 39), (165, .union 483 41),
  (170, .union 483 42), (106, .union 483 43), (127, .union 483 69), (132, .union 483 70), (59, .union 483 71),
  (165, .union 483 73), (170, .union 483 74), (106, .union 483 75), (82, .union 483 100), (119, .union 483 104),
  (41, .union 483 105), (48, .union 483 106), (127, .union 483 133), (132, .union 483 134), (59, .union 483 135),
  (165, .union 483 137), (170, .union 483 138), (106, .union 483 139), (82, .union 483 164), (119, .union 483 168),
  (41, .union 483 169), (48, .union 483 170), (82, .union 483 196), (119, .union 483 200), (41, .union 483 201),
  (48, .union 483 202), (173, .union 483 261), (178, .union 483 262), (117, .union 483 263), (210, .union 483 265),
  (215, .union 483 266), (165, .union 483 267), (127, .union 483 292), (52, .union 483 293), (59, .union 483 294),
  (165, .union 483 296), (100, .union 483 297), (106, .union 483 298), (127, .union 483 324), (52, .union 483 325),
  (59, .union 483 326), (165, .union 483 328), (100, .union 483 329), (106, .union 483 330), (41, .union 483 360),
  (127, .union 483 388), (52, .union 483 389), (59, .union 483 390), (165, .union 483 392), (100, .union 483 393),
  (106, .union 483 394), (41, .union 483 424), (41, .union 483 456), (900, .known 511), (616, .known 510),
  (628, .known 509), (616, .known 507), (707, .known 503), (800, .known 495), (538, .fixed 239 true),
  (1942, .fixed 487 false), (3452, .fixed 491 false), (6938, .fixed 483 true)]

def nineOuterRepairCase131_2 : NineOuterCase nineOuterRepairShape131 where
  d := 239
  a := (some 483)
  proof := .leaf nineOuterRepairLP131_2 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 239 (some 483)) nineOuterRepairLP131_2 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_3 : ShapeLPCombo 9 := [
  (4, .score 0), (14, .score 1), (14, .score 2), (14, .score 3), (14, .score 5),
  (14, .score 6), (14, .score 7), (13, .score 8), (53, .union 39 11), (12, .union 70 44),
  (53, .union 74 15), (19, .union 74 38), (85, .union 77 43), (26, .union 97 15), (26, .union 97 39),
  (53, .union 97 42), (3, .union 134 11), (3, .union 138 7), (22, .union 138 13), (74, .union 138 97),
  (36, .union 161 42), (53, .union 161 134), (7, .union 193 14), (96, .union 193 44), (53, .union 193 134),
  (32, .union 224 14), (35, .union 224 70), (108, .union 262 140), (7, .union 262 161), (85, .union 263 75),
  (6, .union 263 77), (42, .union 266 7), (32, .union 266 161), (82, .union 267 38), (51, .union 268 161),
  (23, .union 268 193), (91, .union 269 71), (9, .union 270 138), (42, .union 289 7), (42, .union 289 13),
  (61, .union 289 70), (42, .union 289 266), (9, .union 294 269), (9, .union 298 263), (9, .union 300 267),
  (42, .union 321 7), (42, .union 321 11), (19, .union 321 42), (42, .union 321 76), (42, .union 321 224),
  (9, .union 330 7), (9, .union 332 15), (115, .union 352 13), (12, .union 353 39), (6, .union 353 43),
  (82, .union 353 135), (42, .union 385 7), (36, .union 385 74), (67, .union 385 76), (42, .union 385 268),
  (9, .union 390 139), (9, .union 394 135), (9, .union 396 139), (82, .union 416 11), (34, .union 416 14),
  (91, .union 417 45), (9, .union 417 267), (36, .union 448 14), (7, .union 448 38), (73, .union 448 139),
  (3, .union 449 15), (6, .union 449 75), (91, .union 449 141), (9, .union 480 326), (179, .union 497 35),
  (179, .union 497 37), (179, .union 497 41), (179, .union 497 67), (179, .union 497 69), (179, .union 497 73),
  (108, .union 497 98), (91, .union 497 99), (108, .union 497 100), (91, .union 497 101), (108, .union 497 104),
  (91, .union 497 105), (179, .union 497 131), (179, .union 497 133), (179, .union 497 137), (108, .union 497 162),
  (91, .union 497 163), (108, .union 497 164), (91, .union 497 165), (108, .union 497 168), (91, .union 497 169),
  (108, .union 497 194), (91, .union 497 195), (108, .union 497 196), (91, .union 497 197), (108, .union 497 200),
  (91, .union 497 201), (186, .union 497 259), (186, .union 497 261), (186, .union 497 265), (115, .union 497 290),
  (100, .union 497 291), (115, .union 497 292), (100, .union 497 293), (115, .union 497 296), (100, .union 497 297),
  (115, .union 497 322), (100, .union 497 323), (115, .union 497 324), (100, .union 497 325), (115, .union 497 328),
  (100, .union 497 329), (9, .union 497 354), (9, .union 497 356), (9, .union 497 360), (115, .union 497 386),
  (100, .union 497 387), (115, .union 497 388), (100, .union 497 389), (115, .union 497 392), (100, .union 497 393),
  (9, .union 497 418), (9, .union 497 420), (9, .union 497 424), (9, .union 497 450), (9, .union 497 452),
  (9, .union 497 456), (900, .known 511), (736, .known 510), (564, .known 509), (564, .known 507),
  (564, .known 503), (800, .known 495), (507, .fixed 239 true), (1711, .fixed 499 false), (1711, .fixed 501 false),
  (1711, .fixed 505 false), (6042, .fixed 497 true)]

def nineOuterRepairCase131_3 : NineOuterCase nineOuterRepairShape131 where
  d := 239
  a := (some 497)
  proof := .leaf nineOuterRepairLP131_3 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 239 (some 497)) nineOuterRepairLP131_3 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_4 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 5),
  (22, .score 6), (11, .score 7), (11, .score 8), (12, .union 35 13), (58, .union 67 13),
  (30, .union 67 38), (88, .union 69 38), (88, .union 70 42), (54, .union 73 15), (46, .union 74 44),
  (89, .union 76 37), (2, .union 98 38), (45, .union 100 13), (14, .union 131 37), (35, .union 131 73),
  (12, .union 133 41), (78, .union 133 97), (155, .union 134 41), (10, .union 134 97), (12, .union 137 35),
  (14, .union 137 74), (89, .union 138 104), (29, .union 139 74), (12, .union 140 42), (86, .union 140 98),
  (43, .union 140 100), (12, .union 140 131), (13, .union 141 35), (166, .union 161 111), (166, .union 162 111),
  (166, .union 164 111), (167, .union 168 111), (100, .union 169 111), (100, .union 170 111), (88, .union 193 111),
  (88, .union 194 111), (88, .union 196 111), (89, .union 200 111), (88, .union 224 111), (167, .union 259 111),
  (167, .union 261 111), (167, .union 262 111), (100, .union 263 111), (169, .union 265 111), (169, .union 266 111),
  (102, .union 267 111), (169, .union 268 111), (102, .union 269 111), (102, .union 270 111), (167, .union 289 111),
  (167, .union 290 111), (100, .union 291 111), (167, .union 292 111), (100, .union 293 111), (100, .union 294 111),
  (169, .union 296 111), (102, .union 297 111), (98, .union 298 163), (17, .union 300 11), (9, .union 300 13),
  (75, .union 300 135), (5, .union 321 14), (44, .union 321 35), (40, .union 321 137), (13, .union 322 133),
  (76, .union 322 138), (21, .union 324 11), (41, .union 324 14), (26, .union 324 133), (1, .union 324 140),
  (91, .union 328 14), (2, .union 329 138), (2, .union 330 140), (2, .union 332 140), (89, .union 352 131),
  (2, .union 360 14), (5, .union 385 42), (112, .union 385 44), (50, .union 385 46), (40, .union 386 37),
  (100, .union 386 45), (6, .union 386 46), (12, .union 386 133), (9, .union 386 140), (100, .union 387 172),
  (12, .union 388 38), (3, .union 388 42), (100, .union 388 43), (9, .union 388 44), (43, .union 388 46),
  (96, .union 389 142), (4, .union 389 298), (29, .union 390 11), (71, .union 390 35), (6, .union 392 7),
  (23, .union 392 37), (98, .union 392 39), (9, .union 392 133), (23, .union 392 135), (9, .union 392 139),
  (4, .union 393 142), (98, .union 393 166), (4, .union 394 133), (98, .union 394 165), (14, .union 396 35),
  (34, .union 396 38), (50, .union 396 42), (3, .union 396 131), (28, .union 416 14), (46, .union 416 15),
  (9, .union 416 42), (12, .union 416 133), (9, .union 416 137), (62, .union 416 139), (57, .union 417 7),
  (31, .union 417 13), (12, .union 417 131), (13, .union 418 13), (87, .union 418 141), (100, .union 420 11),
  (102, .union 424 7), (89, .union 448 137), (2, .union 456 137), (900, .known 511), (610, .known 510),
  (610, .known 509), (610, .known 507), (614, .known 503), (800, .known 495), (768, .fixed 239 false),
  (1952, .fixed 367 false), (720, .fixed 431 false), (536, .fixed 487 true), (4101, .fixed 111 true)]

def nineOuterRepairCase131_4 : NineOuterCase nineOuterRepairShape131 where
  d := 487
  a := (some 111)
  proof := .leaf nineOuterRepairLP131_4 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 487 (some 111)) nineOuterRepairLP131_4 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP131_5 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (10, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (14, .score 8), (89, .union 67 41), (31, .union 74 41), (51, .union 97 11),
  (89, .union 138 35), (24, .union 138 73), (39, .union 161 131), (71, .union 162 74), (9, .union 168 98),
  (5, .union 194 11), (31, .union 194 97), (8, .union 194 104), (197, .union 235 7), (228, .union 235 13),
  (228, .union 235 14), (148, .union 235 15), (190, .union 235 37), (190, .union 235 38), (100, .union 235 39),
  (221, .union 235 44), (139, .union 235 45), (139, .union 235 46), (190, .union 235 69), (190, .union 235 70),
  (100, .union 235 71), (221, .union 235 76), (139, .union 235 77), (139, .union 235 78), (183, .union 235 100),
  (91, .union 235 101), (91, .union 235 102), (130, .union 235 108), (190, .union 235 133), (190, .union 235 134),
  (100, .union 235 135), (221, .union 235 140), (139, .union 235 141), (139, .union 235 142), (183, .union 235 164),
  (91, .union 235 165), (91, .union 235 166), (130, .union 235 172), (183, .union 235 196), (91, .union 235 197),
  (91, .union 235 198), (130, .union 235 204), (82, .union 235 228), (96, .union 259 235), (120, .union 261 42),
  (18, .union 261 74), (60, .union 261 104), (58, .union 262 73), (33, .union 262 104), (101, .union 262 200),
  (4, .union 262 224), (127, .union 265 235), (127, .union 266 235), (18, .union 267 235), (49, .union 268 98),
  (11, .union 268 104), (49, .union 268 131), (82, .union 268 193), (25, .union 268 194), (11, .union 268 200),
  (9, .union 270 75), (12, .union 270 194), (11, .union 271 162), (89, .union 289 235), (89, .union 290 235),
  (71, .union 292 11), (120, .union 292 137), (120, .union 296 235), (9, .union 297 235), (9, .union 298 235),
  (7, .union 300 138), (7, .union 300 263), (89, .union 321 235), (89, .union 322 235), (61, .union 324 168),
  (70, .union 324 224), (59, .union 324 293), (100, .union 325 300), (17, .union 326 263), (24, .union 326 293),
  (120, .union 328 235), (9, .union 329 235), (9, .union 330 235), (31, .union 332 168), (82, .union 352 235),
  (91, .union 356 270), (89, .union 385 235), (89, .union 386 235), (38, .union 388 73), (23, .union 388 98),
  (42, .union 388 161), (11, .union 388 168), (17, .union 388 293), (59, .union 388 326), (9, .union 389 43),
  (91, .union 389 332), (58, .union 390 269), (25, .union 390 300), (17, .union 390 332), (120, .union 392 235),
  (9, .union 393 235), (9, .union 394 235), (9, .union 396 139), (30, .union 396 263), (100, .union 396 294),
  (82, .union 416 235), (91, .union 420 269), (82, .union 448 235), (55, .union 452 263), (36, .union 452 270),
  (900, .known 511), (554, .known 510), (554, .known 509), (800, .known 507), (628, .known 503),
  (800, .known 495), (4827, .fixed 239 false), (548, .fixed 487 true), (859, .fixed 491 false), (7281, .fixed 235 true)]

def nineOuterRepairCase131_5 : NineOuterCase nineOuterRepairShape131 where
  d := 487
  a := (some 235)
  proof := .leaf nineOuterRepairLP131_5 (lpPass_from_nineFast nineOuterRepairShape131 (shapeKnown 9 nineOuterRepairShape131)
    (outerFixed nineOuterRepairShape131 487 (some 235)) nineOuterRepairLP131_5 nineOuterRepairMask131 nineOuterRepairMask131OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
