import CardinalityNineOuterRepair118Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP118_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (16, .score 4), (19, .score 5),
  (11, .score 6), (10, .score 7), (11, .score 8), (30, .union 35 22), (113, .union 38 21),
  (82, .union 194 50), (63, .union 194 52), (6, .union 195 21), (20, .union 195 22), (38, .union 197 35),
  (35, .union 208 49), (50, .union 209 197), (22, .union 210 197), (4, .union 212 19), (61, .union 259 22),
  (47, .union 259 49), (19, .union 261 52), (67, .union 261 208), (41, .union 261 228), (16, .union 262 193),
  (64, .union 262 212), (80, .union 262 224), (59, .union 263 195), (41, .union 263 226), (50, .union 273 193),
  (86, .union 273 196), (88, .union 274 196), (47, .union 274 210), (40, .union 275 208), (19, .union 275 209),
  (110, .union 276 37), (59, .union 278 198), (26, .union 289 193), (29, .union 289 194), (6, .union 289 262),
  (97, .union 290 19), (13, .union 291 195), (18, .union 291 198), (89, .union 292 7), (24, .union 292 22),
  (16, .union 293 21), (31, .union 294 198), (82, .union 304 193), (167, .union 311 67), (167, .union 311 69),
  (167, .union 311 70), (100, .union 311 71), (135, .union 311 81), (135, .union 311 82), (59, .union 311 83),
  (135, .union 311 84), (59, .union 311 85), (59, .union 311 86), (113, .union 311 97), (113, .union 311 98),
  (31, .union 311 99), (113, .union 311 100), (31, .union 311 101), (31, .union 311 102), (82, .union 311 112),
  (174, .union 311 131), (174, .union 311 133), (174, .union 311 134), (109, .union 311 135), (142, .union 311 145),
  (142, .union 311 146), (69, .union 311 147), (142, .union 311 148), (69, .union 311 149), (69, .union 311 150),
  (120, .union 311 161), (120, .union 311 162), (41, .union 311 163), (120, .union 311 164), (41, .union 311 165),
  (41, .union 311 166), (89, .union 311 176), (167, .union 321 311), (167, .union 322 311), (100, .union 323 311),
  (167, .union 324 311), (100, .union 325 311), (100, .union 326 311), (135, .union 336 311), (59, .union 337 311),
  (59, .union 338 311), (59, .union 340 311), (113, .union 352 311), (31, .union 353 311), (31, .union 354 311),
  (31, .union 356 311), (174, .union 385 311), (174, .union 386 311), (109, .union 387 311), (174, .union 388 311),
  (109, .union 389 311), (109, .union 390 311), (142, .union 400 311), (69, .union 401 311), (69, .union 402 311),
  (69, .union 404 311), (120, .union 416 311), (41, .union 417 311), (41, .union 418 311), (41, .union 420 311),
  (34, .union 448 7), (59, .union 448 23), (46, .union 448 35), (3, .union 448 37), (31, .union 448 39),
  (34, .union 449 19), (59, .union 449 277), (16, .union 449 293), (41, .union 450 225), (53, .union 450 289),
  (16, .union 450 290), (44, .union 452 7), (41, .union 452 224), (25, .union 452 276), (10, .union 464 195),
  (59, .union 464 259), (41, .union 480 261), (900, .known 511), (611, .known 510), (611, .known 509),
  (611, .known 507), (800, .known 503), (533, .fixed 247 true), (2473, .fixed 375 false), (2739, .fixed 439 false),
  (6618, .fixed 311 true)]

def nineOuterRepairCase118_0 : NineOuterCase nineOuterRepairShape118 where
  d := 247
  a := (some 311)
  proof := .leaf nineOuterRepairLP118_0 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 247 (some 311)) nineOuterRepairLP118_0 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_1 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (14, .score 4), (14, .score 5), (14, .score 6),
  (17, .score 7), (13, .score 8), (105, .union 98 81), (36, .union 133 19), (47, .union 133 97),
  (14, .union 133 112), (10, .union 134 97), (95, .union 148 67), (47, .union 149 97), (17, .union 164 67),
  (5, .union 164 135), (112, .union 196 35), (74, .union 197 112), (47, .union 198 148), (53, .union 198 149),
  (91, .union 212 135), (71, .union 259 82), (25, .union 259 133), (23, .union 259 196), (36, .union 273 133),
  (76, .union 273 134), (36, .union 274 134), (76, .union 274 164), (4, .union 275 135), (5, .union 275 164),
  (41, .union 289 134), (17, .union 289 148), (36, .union 290 164), (48, .union 290 196), (9, .union 304 112),
  (31, .union 304 133), (105, .union 321 49), (7, .union 321 304), (26, .union 322 134), (23, .union 322 148),
  (54, .union 322 289), (9, .union 322 291), (9, .union 323 135), (44, .union 336 164), (28, .union 336 290),
  (105, .union 352 50), (213, .union 371 7), (206, .union 371 21), (206, .union 371 22), (130, .union 371 23),
  (206, .union 371 37), (206, .union 371 38), (130, .union 371 39), (198, .union 371 52), (120, .union 371 53),
  (120, .union 371 54), (206, .union 371 69), (206, .union 371 70), (130, .union 371 71), (198, .union 371 84),
  (120, .union 371 85), (120, .union 371 86), (198, .union 371 100), (120, .union 371 101), (120, .union 371 102),
  (111, .union 371 116), (96, .union 371 131), (89, .union 371 145), (89, .union 371 146), (89, .union 371 161),
  (89, .union 371 162), (82, .union 371 176), (89, .union 371 193), (89, .union 371 194), (82, .union 371 208),
  (82, .union 371 224), (213, .union 371 261), (213, .union 371 262), (139, .union 371 263), (206, .union 371 276),
  (130, .union 371 277), (130, .union 371 278), (206, .union 371 292), (130, .union 371 293), (130, .union 371 294),
  (120, .union 371 308), (206, .union 371 324), (130, .union 371 325), (130, .union 371 326), (120, .union 371 340),
  (120, .union 371 356), (96, .union 385 371), (96, .union 386 371), (76, .union 388 19), (34, .union 388 82),
  (47, .union 388 304), (33, .union 388 336), (18, .union 389 150), (91, .union 389 180), (8, .union 390 197),
  (91, .union 390 228), (11, .union 390 304), (89, .union 400 371), (100, .union 404 165), (89, .union 416 371),
  (82, .union 420 150), (18, .union 420 197), (89, .union 448 371), (100, .union 452 166), (900, .known 511),
  (572, .known 510), (572, .known 509), (800, .known 507), (800, .known 503), (499, .fixed 247 true),
  (5133, .fixed 375 false), (633, .fixed 499 false), (7300, .fixed 371 true)]

def nineOuterRepairCase118_1 : NineOuterCase nineOuterRepairShape118 where
  d := 247
  a := (some 371)
  proof := .leaf nineOuterRepairLP118_1 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 247 (some 371)) nineOuterRepairLP118_1 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_2 : ShapeLPCombo 9 := [
  (10, .score 0), (14, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (45, .union 70 54), (31, .union 81 38), (8, .union 81 39),
  (100, .union 86 39), (67, .union 102 23), (11, .union 112 102), (11, .union 134 49), (75, .union 134 81),
  (87, .union 145 38), (38, .union 161 71), (34, .union 161 112), (37, .union 176 112), (2, .union 193 22),
  (56, .union 193 38), (82, .union 208 7), (82, .union 224 7), (117, .union 262 97), (30, .union 262 145),
  (44, .union 262 176), (45, .union 263 161), (100, .union 263 198), (8, .union 273 71), (110, .union 273 134),
  (100, .union 278 71), (68, .union 289 70), (49, .union 289 135), (4, .union 294 81), (96, .union 294 135),
  (82, .union 304 70), (96, .union 321 22), (21, .union 321 38), (100, .union 326 166), (22, .union 336 39),
  (60, .union 336 150), (78, .union 352 23), (4, .union 352 262), (11, .union 385 39), (107, .union 385 49),
  (5, .union 390 39), (55, .union 390 54), (40, .union 390 150), (67, .union 400 7), (15, .union 400 22),
  (22, .union 416 102), (60, .union 416 193), (82, .union 448 22), (223, .union 497 19), (124, .union 497 21),
  (223, .union 497 35), (124, .union 497 37), (188, .union 497 50), (136, .union 497 51), (89, .union 497 52),
  (9, .union 497 53), (223, .union 497 67), (124, .union 497 69), (188, .union 497 82), (136, .union 497 83),
  (89, .union 497 84), (9, .union 497 85), (188, .union 497 98), (136, .union 497 99), (89, .union 497 100),
  (9, .union 497 101), (91, .union 497 114), (223, .union 497 131), (124, .union 497 133), (188, .union 497 146),
  (136, .union 497 147), (89, .union 497 148), (9, .union 497 149), (188, .union 497 162), (136, .union 497 163),
  (89, .union 497 164), (9, .union 497 165), (91, .union 497 178), (188, .union 497 194), (136, .union 497 195),
  (89, .union 497 196), (9, .union 497 197), (91, .union 497 210), (91, .union 497 226), (223, .union 497 259),
  (124, .union 497 261), (188, .union 497 274), (136, .union 497 275), (89, .union 497 276), (9, .union 497 277),
  (188, .union 497 290), (136, .union 497 291), (89, .union 497 292), (9, .union 497 293), (91, .union 497 306),
  (188, .union 497 322), (136, .union 497 323), (89, .union 497 324), (9, .union 497 325), (91, .union 497 338),
  (91, .union 497 354), (188, .union 497 386), (136, .union 497 387), (89, .union 497 388), (9, .union 497 389),
  (91, .union 497 402), (91, .union 497 418), (91, .union 497 450), (900, .known 511), (628, .known 510),
  (800, .known 509), (560, .known 507), (800, .known 503), (473, .fixed 247 true), (4780, .fixed 499 false),
  (901, .fixed 501 false), (7285, .fixed 497 true)]

def nineOuterRepairCase118_2 : NineOuterCase nineOuterRepairShape118 where
  d := 247
  a := (some 497)
  proof := .leaf nineOuterRepairLP118_2 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 247 (some 497)) nineOuterRepairLP118_2 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_3 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (14, .score 2), (14, .score 4), (14, .score 5),
  (14, .score 6), (14, .score 7), (3, .score 8), (67, .union 112 19), (67, .union 131 69),
  (42, .union 131 70), (11, .union 133 70), (6, .union 224 67), (81, .union 224 134), (3, .union 259 21),
  (31, .union 259 176), (22, .union 259 224), (25, .union 261 70), (108, .union 261 208), (42, .union 262 35),
  (78, .union 262 176), (17, .union 263 70), (25, .union 277 35), (58, .union 291 278), (42, .union 293 19),
  (19, .union 304 7), (42, .union 304 21), (42, .union 304 22), (83, .union 304 263), (42, .union 325 291),
  (28, .union 326 134), (89, .union 336 7), (97, .union 336 133), (64, .union 352 21), (42, .union 352 259),
  (39, .union 352 262), (42, .union 352 325), (100, .union 368 294), (25, .union 387 22), (75, .union 387 277),
  (100, .union 389 323), (100, .union 390 275), (42, .union 400 22), (108, .union 400 37), (19, .union 400 38),
  (17, .union 400 325), (42, .union 416 38), (103, .union 416 67), (42, .union 416 112), (47, .union 432 259),
  (53, .union 432 261), (42, .union 448 35), (47, .union 448 38), (42, .union 448 69), (14, .union 448 70),
  (42, .union 448 259), (28, .union 464 262), (72, .union 464 326), (42, .union 480 278), (58, .union 480 293),
  (108, .union 504 49), (108, .union 504 50), (108, .union 504 52), (108, .union 504 81), (108, .union 504 82),
  (108, .union 504 84), (108, .union 504 97), (108, .union 504 98), (108, .union 504 100), (108, .union 504 145),
  (108, .union 504 146), (108, .union 504 148), (108, .union 504 161), (108, .union 504 162), (108, .union 504 164),
  (108, .union 504 193), (108, .union 504 194), (108, .union 504 196), (186, .union 504 273), (186, .union 504 274),
  (186, .union 504 276), (186, .union 504 289), (186, .union 504 290), (186, .union 504 292), (100, .union 504 305),
  (100, .union 504 306), (100, .union 504 308), (186, .union 504 321), (186, .union 504 322), (186, .union 504 324),
  (100, .union 504 337), (100, .union 504 338), (100, .union 504 340), (100, .union 504 353), (100, .union 504 354),
  (100, .union 504 356), (186, .union 504 385), (186, .union 504 386), (186, .union 504 388), (100, .union 504 401),
  (100, .union 504 402), (100, .union 504 404), (100, .union 504 417), (100, .union 504 418), (100, .union 504 420),
  (100, .union 504 449), (100, .union 504 450), (100, .union 504 452), (900, .known 511), (564, .known 510),
  (564, .known 509), (564, .known 507), (800, .known 503), (658, .fixed 247 true), (1711, .fixed 505 false),
  (1711, .fixed 506 false), (1711, .fixed 508 false), (6042, .fixed 504 true)]

def nineOuterRepairCase118_3 : NineOuterCase nineOuterRepairShape118 where
  d := 247
  a := (some 504)
  proof := .leaf nineOuterRepairLP118_3 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 247 (some 504)) nineOuterRepairLP118_3 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_4 : ShapeLPCombo 9 := [
  (12, .score 0), (10, .score 1), (6, .score 2), (17, .score 4), (17, .score 5),
  (17, .score 6), (10, .score 7), (12, .score 8), (40, .union 35 21), (32, .union 35 22),
  (83, .union 67 49), (44, .union 69 22), (60, .union 69 52), (67, .union 70 50), (57, .union 70 52),
  (28, .union 82 7), (56, .union 84 37), (67, .union 97 82), (72, .union 100 7), (27, .union 101 21),
  (45, .union 112 67), (173, .union 131 119), (206, .union 133 119), (218, .union 134 119), (158, .union 135 119),
  (128, .union 145 119), (140, .union 146 119), (58, .union 147 119), (173, .union 148 119), (100, .union 149 119),
  (116, .union 150 119), (128, .union 161 119), (140, .union 162 119), (58, .union 163 119), (173, .union 164 119),
  (100, .union 165 119), (116, .union 166 119), (95, .union 176 119), (16, .union 178 119), (58, .union 180 119),
  (128, .union 193 119), (140, .union 194 119), (58, .union 195 119), (173, .union 196 119), (100, .union 197 119),
  (116, .union 198 119), (95, .union 208 119), (16, .union 210 119), (58, .union 212 119), (95, .union 224 119),
  (16, .union 226 119), (58, .union 228 119), (161, .union 259 119), (193, .union 261 119), (206, .union 262 119),
  (142, .union 263 119), (116, .union 273 119), (128, .union 274 119), (42, .union 275 119), (161, .union 276 119),
  (84, .union 277 119), (100, .union 278 119), (116, .union 289 119), (128, .union 290 119), (42, .union 291 119),
  (161, .union 292 119), (84, .union 293 119), (100, .union 294 119), (83, .union 304 119), (42, .union 308 119),
  (116, .union 321 119), (128, .union 322 119), (42, .union 323 119), (161, .union 324 119), (84, .union 325 119),
  (100, .union 326 119), (83, .union 336 119), (42, .union 340 119), (83, .union 352 119), (42, .union 356 119),
  (56, .union 385 35), (47, .union 385 70), (58, .union 385 102), (72, .union 386 19), (7, .union 386 23),
  (2, .union 386 38), (44, .union 386 81), (42, .union 386 85), (5, .union 386 112), (50, .union 387 23),
  (50, .union 387 39), (56, .union 388 19), (55, .union 388 84), (95, .union 388 98), (21, .union 389 21),
  (21, .union 389 37), (42, .union 389 53), (16, .union 389 97), (43, .union 389 100), (2, .union 390 22),
  (98, .union 390 71), (58, .union 390 86), (89, .union 400 38), (39, .union 400 81), (42, .union 401 23),
  (11, .union 402 7), (47, .union 402 39), (28, .union 404 50), (11, .union 404 52), (75, .union 416 7),
  (53, .union 416 22), (42, .union 417 38), (58, .union 418 54), (49, .union 420 21), (36, .union 420 69),
  (15, .union 420 101), (19, .union 448 7), (24, .union 448 21), (84, .union 448 37), (4, .union 449 39),
  (21, .union 449 69), (18, .union 449 404), (2, .union 450 71), (13, .union 450 100), (44, .union 450 404),
  (42, .union 452 22), (40, .union 452 38), (2, .union 452 70), (17, .union 452 84), (900, .known 511),
  (596, .known 510), (626, .known 509), (706, .known 507), (800, .known 503), (2880, .fixed 247 false),
  (2422, .fixed 375 false), (617, .fixed 499 true), (6680, .fixed 119 true)]

def nineOuterRepairCase118_4 : NineOuterCase nineOuterRepairShape118 where
  d := 499
  a := (some 119)
  proof := .leaf nineOuterRepairLP118_4 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 499 (some 119)) nineOuterRepairLP118_4 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_5 : ShapeLPCombo 9 := [
  (14, .score 0), (10, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (57, .union 133 97), (89, .union 161 21), (36, .union 176 49),
  (45, .union 176 133), (32, .union 193 97), (15, .union 193 100), (9, .union 208 85), (73, .union 208 100),
  (4, .union 224 193), (230, .union 245 7), (195, .union 245 19), (223, .union 245 22), (145, .union 245 23),
  (195, .union 245 35), (223, .union 245 38), (145, .union 245 39), (188, .union 245 50), (100, .union 245 51),
  (136, .union 245 54), (195, .union 245 67), (223, .union 245 70), (145, .union 245 71), (188, .union 245 82),
  (100, .union 245 83), (136, .union 245 86), (188, .union 245 98), (100, .union 245 99), (136, .union 245 102),
  (91, .union 245 114), (195, .union 245 131), (223, .union 245 134), (145, .union 245 135), (188, .union 245 146),
  (100, .union 245 147), (136, .union 245 150), (188, .union 245 162), (100, .union 245 163), (136, .union 245 166),
  (91, .union 245 178), (188, .union 245 194), (100, .union 245 195), (136, .union 245 198), (91, .union 245 210),
  (91, .union 245 226), (82, .union 259 52), (98, .union 259 84), (15, .union 259 100), (124, .union 261 245),
  (26, .union 262 81), (11, .union 262 84), (9, .union 262 101), (70, .union 262 145), (9, .union 262 149),
  (11, .union 262 164), (9, .union 262 197), (78, .union 262 224), (33, .union 263 164), (89, .union 273 245),
  (67, .union 274 112), (73, .union 274 164), (37, .union 274 193), (117, .union 276 245), (9, .union 277 245),
  (11, .union 278 52), (9, .union 278 165), (56, .union 278 196), (89, .union 289 245), (117, .union 290 148),
  (51, .union 290 196), (117, .union 292 245), (9, .union 293 245), (15, .union 294 112), (22, .union 294 133),
  (33, .union 294 275), (82, .union 304 245), (91, .union 306 263), (89, .union 321 245), (124, .union 322 37),
  (24, .union 322 52), (9, .union 322 53), (30, .union 322 291), (19, .union 323 145), (61, .union 323 278),
  (117, .union 324 245), (9, .union 325 245), (82, .union 336 245), (14, .union 338 100), (21, .union 338 263),
  (56, .union 338 275), (82, .union 352 245), (11, .union 354 294), (89, .union 385 245), (53, .union 386 49),
  (124, .union 386 69), (11, .union 386 196), (55, .union 387 294), (45, .union 387 326), (117, .union 388 245),
  (9, .union 389 245), (35, .union 390 21), (11, .union 390 274), (70, .union 390 291), (20, .union 390 323),
  (82, .union 400 245), (11, .union 402 275), (80, .union 402 354), (82, .union 416 245), (91, .union 418 326),
  (82, .union 448 245), (63, .union 450 81), (8, .union 450 84), (20, .union 450 290), (900, .known 511),
  (560, .known 510), (800, .known 509), (628, .known 507), (800, .known 503), (4921, .fixed 247 false),
  (548, .fixed 499 true), (776, .fixed 501 false), (7273, .fixed 245 true)]

def nineOuterRepairCase118_5 : NineOuterCase nineOuterRepairShape118 where
  d := 499
  a := (some 245)
  proof := .leaf nineOuterRepairLP118_5 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 499 (some 245)) nineOuterRepairLP118_5 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
