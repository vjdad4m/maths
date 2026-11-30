import CardinalityNineOuterRepair140Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP140_12 : ShapeLPCombo 9 := [
  (14, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (10, .score 5), (21, .score 7), (14, .score 8), (34, .union 46 23), (45, .union 53 46),
  (62, .union 54 41), (38, .union 131 21), (44, .union 131 38), (82, .union 133 25), (78, .union 134 26),
  (32, .union 134 54), (82, .union 137 19), (78, .union 138 56), (32, .union 138 62), (40, .union 140 25),
  (55, .union 140 35), (15, .union 140 56), (40, .union 145 26), (26, .union 145 50), (15, .union 145 58),
  (110, .union 146 44), (98, .union 148 41), (12, .union 148 49), (31, .union 152 44), (6, .union 152 46),
  (15, .union 152 51), (55, .union 152 53), (2, .union 152 54), (82, .union 161 28), (10, .union 162 22),
  (83, .union 162 28), (17, .union 162 29), (7, .union 164 21), (103, .union 164 49), (36, .union 166 50),
  (78, .union 168 14), (32, .union 168 52), (131, .union 265 22), (116, .union 266 37), (29, .union 266 39),
  (15, .union 266 263), (64, .union 267 60), (26, .union 268 19), (12, .union 268 62), (110, .union 268 176),
  (11, .union 268 259), (40, .union 269 54), (24, .union 269 58), (18, .union 270 7), (2, .union 270 23),
  (28, .union 270 43), (52, .union 270 57), (115, .union 273 38), (2, .union 273 42), (14, .union 273 46),
  (100, .union 274 45), (26, .union 274 172), (33, .union 274 261), (64, .union 275 60), (78, .union 276 35),
  (82, .union 276 42), (33, .union 277 26), (31, .union 277 56), (11, .union 278 19), (48, .union 278 57),
  (33, .union 278 58), (8, .union 278 60), (44, .union 280 13), (71, .union 280 39), (44, .union 280 259),
  (36, .union 282 150), (28, .union 282 156), (36, .union 282 170), (28, .union 284 35), (72, .union 284 43),
  (99, .union 289 30), (33, .union 289 262), (76, .union 290 29), (36, .union 290 142), (36, .union 290 154),
  (11, .union 290 261), (64, .union 291 56), (44, .union 292 13), (37, .union 292 25), (23, .union 292 27),
  (10, .union 292 172), (36, .union 292 184), (9, .union 292 281), (64, .union 293 58), (21, .union 294 13),
  (7, .union 294 29), (36, .union 294 178), (36, .union 294 180), (115, .union 296 21), (44, .union 296 49),
  (46, .union 297 22), (18, .union 297 30), (12, .union 298 11), (56, .union 298 51), (32, .union 298 259),
  (77, .union 300 27), (23, .union 300 51), (7, .union 304 11), (100, .union 304 15), (44, .union 304 37),
  (8, .union 304 156), (64, .union 305 42), (50, .union 306 13), (5, .union 306 44), (44, .union 306 259),
  (100, .union 308 11), (64, .union 312 23), (36, .union 312 263), (18, .union 385 46), (36, .union 385 261),
  (54, .union 386 14), (28, .union 386 38), (56, .union 388 14), (20, .union 388 30), (6, .union 388 51),
  (40, .union 392 19), (39, .union 392 42), (2, .union 392 52), (34, .union 400 50), (47, .union 400 262),
  (41, .union 416 11), (41, .union 416 44), (141, .union 448 7), (11, .union 448 262), (55, .union 449 281),
  (36, .union 450 26), (51, .union 450 261), (4, .union 450 263), (19, .union 452 46), (63, .union 452 52),
  (9, .union 452 263), (91, .union 456 50), (23, .union 464 28), (68, .union 464 262), (91, .union 480 52),
  (900, .known 511), (560, .known 510), (628, .known 509), (628, .known 507), (628, .known 503),
  (628, .known 495), (628, .known 479), (800, .known 447), (978, .fixed 319 false), (397, .fixed 463 true),
  (337, .fixed 435 true)]

def nineOuterRepairCase140_12 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 435)
  proof := .leaf nineOuterRepairLP140_12 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 435)) nineOuterRepairLP140_12 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_13 : ShapeLPCombo 9 := [
  (10, .score 0), (10, .score 1), (14, .score 2), (14, .score 3), (7, .score 4),
  (10, .score 5), (18, .score 7), (18, .score 8), (39, .union 43 38), (52, .union 44 19),
  (41, .union 60 15), (47, .union 60 19), (135, .union 131 56), (8, .union 140 38), (20, .union 140 39),
  (51, .union 140 52), (83, .union 145 28), (41, .union 145 37), (35, .union 145 57), (13, .union 146 13),
  (41, .union 146 38), (42, .union 146 42), (42, .union 146 55), (22, .union 146 57), (32, .union 156 19),
  (60, .union 164 29), (49, .union 164 41), (34, .union 165 43), (34, .union 166 58), (32, .union 168 52),
  (7, .union 168 57), (34, .union 169 58), (34, .union 170 38), (45, .union 180 39), (21, .union 180 57),
  (13, .union 184 15), (53, .union 184 46), (103, .union 259 52), (32, .union 259 57), (82, .union 268 19),
  (77, .union 273 42), (83, .union 273 44), (10, .union 274 28), (40, .union 274 29), (86, .union 274 37),
  (23, .union 274 43), (59, .union 275 30), (41, .union 275 59), (32, .union 284 45), (67, .union 292 13),
  (41, .union 292 54), (34, .union 293 39), (18, .union 294 30), (17, .union 294 147), (55, .union 296 13),
  (53, .union 296 14), (12, .union 297 60), (14, .union 298 15), (2, .union 298 39), (17, .union 298 57),
  (15, .union 308 46), (51, .union 308 56), (66, .union 312 54), (38, .union 385 28), (42, .union 385 42),
  (2, .union 385 147), (82, .union 386 147), (62, .union 400 14), (6, .union 400 43), (36, .union 400 45),
  (3, .union 400 140), (32, .union 401 53), (32, .union 402 58), (40, .union 448 38), (112, .union 448 41),
  (69, .union 449 168), (22, .union 449 297), (20, .union 450 14), (23, .union 450 30), (34, .union 450 37),
  (14, .union 450 58), (103, .union 464 53), (20, .union 464 58), (28, .union 465 28), (28, .union 466 54),
  (162, .union 467 7), (161, .union 467 11), (186, .union 467 21), (186, .union 467 22), (134, .union 467 23),
  (186, .union 467 25), (186, .union 467 26), (134, .union 467 27), (188, .union 467 35), (213, .union 467 49),
  (213, .union 467 50), (168, .union 467 51), (109, .union 467 133), (109, .union 467 134), (34, .union 467 135),
  (108, .union 467 137), (108, .union 467 138), (34, .union 467 139), (133, .union 467 148), (66, .union 467 149),
  (66, .union 467 150), (133, .union 467 152), (66, .union 467 153), (66, .union 467 154), (135, .union 467 161),
  (135, .union 467 162), (68, .union 467 163), (160, .union 467 176), (100, .union 467 177), (100, .union 467 178),
  (109, .union 467 261), (109, .union 467 262), (34, .union 467 263), (108, .union 467 265), (108, .union 467 266),
  (34, .union 467 267), (133, .union 467 276), (66, .union 467 277), (66, .union 467 278), (133, .union 467 280),
  (66, .union 467 281), (66, .union 467 282), (135, .union 467 289), (135, .union 467 290), (68, .union 467 291),
  (160, .union 467 304), (100, .union 467 305), (100, .union 467 306), (56, .union 467 388), (55, .union 467 392),
  (82, .union 467 416), (32, .union 467 432), (57, .union 467 452), (56, .union 467 456), (91, .union 480 467),
  (28, .union 496 467), (900, .known 511), (628, .known 510), (628, .known 509), (565, .known 507),
  (563, .known 503), (688, .known 495), (628, .known 479), (800, .known 447), (450, .fixed 463 true),
  (1477, .fixed 471 false), (1465, .fixed 475 false), (2125, .fixed 499 false), (6138, .fixed 467 true)]

def nineOuterRepairCase140_13 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 467)
  proof := .leaf nineOuterRepairLP140_13 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 467)) nineOuterRepairLP140_13 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP140_14 : ShapeLPCombo 9 := [
  (10, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (5, .score 4),
  (7, .score 5), (19, .score 7), (19, .score 8), (11, .union 29 27), (46, .union 39 29),
  (23, .union 42 15), (6, .union 43 7), (21, .union 46 27), (28, .union 54 27), (17, .union 54 43),
  (80, .union 134 42), (2, .union 134 49), (82, .union 138 60), (29, .union 140 14), (53, .union 140 54),
  (70, .union 145 11), (33, .union 145 59), (57, .union 145 61), (42, .union 150 27), (42, .union 154 29),
  (42, .union 156 49), (88, .union 161 7), (62, .union 161 13), (58, .union 165 55), (2, .union 166 55),
  (27, .union 166 59), (28, .union 170 49), (28, .union 172 43), (72, .union 176 11), (26, .union 176 15),
  (36, .union 176 22), (36, .union 176 26), (13, .union 176 46), (80, .union 177 23), (50, .union 177 58),
  (82, .union 262 49), (52, .union 266 44), (29, .union 266 49), (31, .union 268 46), (50, .union 268 54),
  (15, .union 273 14), (60, .union 273 42), (84, .union 273 44), (2, .union 273 61), (19, .union 278 58),
  (24, .union 278 62), (14, .union 282 13), (29, .union 282 60), (30, .union 284 23), (13, .union 284 58),
  (62, .union 289 26), (88, .union 289 38), (28, .union 294 44), (1, .union 298 23), (11, .union 298 46),
  (16, .union 298 58), (28, .union 300 39), (20, .union 304 26), (36, .union 304 28), (91, .union 304 30),
  (36, .union 304 38), (32, .union 305 39), (97, .union 305 45), (67, .union 385 13), (75, .union 400 14),
  (25, .union 400 49), (21, .union 401 29), (2, .union 401 42), (37, .union 416 22), (17, .union 416 26),
  (35, .union 416 49), (9, .union 417 45), (51, .union 432 58), (104, .union 448 28), (34, .union 448 38),
  (10, .union 449 23), (7, .union 449 38), (55, .union 449 43), (40, .union 464 26), (36, .union 464 28),
  (38, .union 464 60), (17, .union 465 27), (49, .union 480 7), (51, .union 480 22), (52, .union 496 22),
  (198, .union 497 19), (198, .union 497 21), (198, .union 497 25), (187, .union 497 35), (187, .union 497 37),
  (187, .union 497 41), (220, .union 497 50), (178, .union 497 51), (220, .union 497 52), (178, .union 497 53),
  (220, .union 497 56), (178, .union 497 57), (105, .union 497 131), (105, .union 497 133), (105, .union 497 137),
  (138, .union 497 146), (72, .union 497 147), (138, .union 497 148), (72, .union 497 149), (138, .union 497 152),
  (72, .union 497 153), (127, .union 497 162), (58, .union 497 163), (127, .union 497 164), (127, .union 497 168),
  (58, .union 497 169), (100, .union 497 178), (100, .union 497 180), (100, .union 497 184), (105, .union 497 259),
  (105, .union 497 261), (105, .union 497 265), (138, .union 497 274), (72, .union 497 275), (138, .union 497 276),
  (72, .union 497 277), (138, .union 497 280), (72, .union 497 281), (127, .union 497 290), (58, .union 497 291),
  (127, .union 497 292), (58, .union 497 293), (127, .union 497 296), (58, .union 497 297), (100, .union 497 306),
  (100, .union 497 308), (100, .union 497 312), (44, .union 497 386), (44, .union 497 388), (44, .union 497 392),
  (42, .union 497 450), (42, .union 497 452), (42, .union 497 456), (900, .known 511), (628, .known 510),
  (573, .known 509), (573, .known 507), (573, .known 503), (708, .known 495), (682, .known 479),
  (800, .known 447), (515, .fixed 463 true), (1766, .fixed 499 false), (1709, .fixed 501 false), (1766, .fixed 505 false),
  (6219, .fixed 497 true)]

def nineOuterRepairCase140_14 : NineOuterCase nineOuterRepairShape140 where
  d := 463
  a := (some 497)
  proof := .leaf nineOuterRepairLP140_14 (lpPass_from_nineFast nineOuterRepairShape140 (shapeKnown 9 nineOuterRepairShape140)
    (outerFixed nineOuterRepairShape140 463 (some 497)) nineOuterRepairLP140_14 nineOuterRepairMask140 nineOuterRepairMask140OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
