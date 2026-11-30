import CardinalityNineOuterRepair118Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP118_6 : ShapeLPCombo 9 := [
  (14, .score 1), (10, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (48, .union 71 51), (117, .union 84 35), (41, .union 99 23),
  (56, .union 112 19), (72, .union 131 100), (26, .union 131 112), (48, .union 147 39), (52, .union 147 51),
  (42, .union 148 35), (66, .union 148 67), (3, .union 164 71), (22, .union 176 23), (17, .union 176 67),
  (4, .union 176 131), (32, .union 176 135), (36, .union 196 35), (40, .union 208 7), (34, .union 208 131),
  (8, .union 208 176), (82, .union 224 7), (114, .union 259 164), (81, .union 259 196), (45, .union 263 100),
  (100, .union 263 195), (89, .union 275 135), (31, .union 276 39), (86, .union 276 67), (34, .union 291 71),
  (66, .union 291 83), (45, .union 292 99), (44, .union 304 19), (26, .union 304 67), (11, .union 304 275),
  (60, .union 323 23), (15, .union 323 99), (25, .union 323 135), (117, .union 324 52), (60, .union 336 71),
  (22, .union 336 131), (82, .union 352 7), (66, .union 387 39), (34, .union 387 83), (95, .union 388 19),
  (22, .union 388 23), (82, .union 400 163), (26, .union 416 7), (37, .union 416 131), (18, .union 416 163),
  (9, .union 448 148), (72, .union 448 292), (223, .union 500 21), (124, .union 500 22), (223, .union 500 37),
  (124, .union 500 38), (188, .union 500 49), (89, .union 500 50), (136, .union 500 53), (9, .union 500 54),
  (223, .union 500 69), (124, .union 500 70), (188, .union 500 81), (89, .union 500 82), (136, .union 500 85),
  (9, .union 500 86), (188, .union 500 97), (89, .union 500 98), (136, .union 500 101), (9, .union 500 102),
  (91, .union 500 113), (223, .union 500 133), (124, .union 500 134), (188, .union 500 145), (89, .union 500 146),
  (136, .union 500 149), (9, .union 500 150), (188, .union 500 161), (89, .union 500 162), (136, .union 500 165),
  (9, .union 500 166), (91, .union 500 177), (188, .union 500 193), (89, .union 500 194), (136, .union 500 197),
  (9, .union 500 198), (91, .union 500 209), (91, .union 500 225), (223, .union 500 261), (124, .union 500 262),
  (188, .union 500 273), (89, .union 500 274), (136, .union 500 277), (9, .union 500 278), (188, .union 500 289),
  (89, .union 500 290), (136, .union 500 293), (9, .union 500 294), (91, .union 500 305), (188, .union 500 321),
  (89, .union 500 322), (136, .union 500 325), (9, .union 500 326), (91, .union 500 337), (91, .union 500 353),
  (188, .union 500 385), (89, .union 500 386), (136, .union 500 389), (9, .union 500 390), (91, .union 500 401),
  (91, .union 500 417), (91, .union 500 449), (900, .known 511), (800, .known 510), (560, .known 509),
  (628, .known 507), (800, .known 503), (548, .fixed 499 true), (4780, .fixed 501 false), (901, .fixed 502 false),
  (7285, .fixed 500 true)]

def nineOuterRepairCase118_6 : NineOuterCase nineOuterRepairShape118 where
  d := 499
  a := (some 500)
  proof := .leaf nineOuterRepairLP118_6 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 499 (some 500)) nineOuterRepairLP118_6 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_7 : ShapeLPCombo 9 := [
  (14, .score 0), (14, .score 1), (3, .score 2), (14, .score 4), (14, .score 5),
  (14, .score 6), (14, .score 7), (14, .score 8), (42, .union 35 21), (42, .union 67 38),
  (36, .union 70 53), (42, .union 71 19), (58, .union 71 54), (58, .union 85 38), (42, .union 85 54),
  (17, .union 86 53), (42, .union 112 69), (42, .union 131 21), (47, .union 131 53), (42, .union 133 38),
  (100, .union 133 102), (28, .union 134 67), (42, .union 149 37), (100, .union 150 69), (67, .union 165 22),
  (61, .union 166 23), (39, .union 166 67), (64, .union 176 7), (42, .union 176 22), (3, .union 176 35),
  (69, .union 197 39), (31, .union 197 101), (14, .union 198 7), (19, .union 198 35), (42, .union 208 134),
  (19, .union 259 37), (47, .union 259 101), (42, .union 259 133), (67, .union 261 208), (36, .union 261 224),
  (6, .union 262 86), (67, .union 262 112), (72, .union 262 224), (22, .union 263 38), (78, .union 263 86),
  (100, .union 277 70), (31, .union 278 39), (28, .union 278 69), (42, .union 278 261), (39, .union 293 23),
  (3, .union 293 133), (58, .union 293 149), (100, .union 294 135), (33, .union 304 35), (75, .union 304 134),
  (19, .union 325 131), (33, .union 325 165), (42, .union 326 7), (17, .union 326 21), (42, .union 326 134),
  (36, .union 336 22), (72, .union 336 37), (25, .union 352 19), (42, .union 352 37), (42, .union 352 70),
  (11, .union 389 37), (22, .union 389 101), (67, .union 389 198), (42, .union 390 22), (11, .union 390 35),
  (47, .union 390 325), (42, .union 400 19), (17, .union 400 69), (8, .union 400 70), (42, .union 400 261),
  (67, .union 416 7), (42, .union 416 262), (86, .union 448 21), (22, .union 448 38), (108, .union 504 49),
  (108, .union 504 50), (186, .union 504 52), (108, .union 504 81), (108, .union 504 82), (186, .union 504 84),
  (108, .union 504 97), (108, .union 504 98), (186, .union 504 100), (100, .union 504 116), (108, .union 504 145),
  (108, .union 504 146), (186, .union 504 148), (108, .union 504 161), (108, .union 504 162), (186, .union 504 164),
  (100, .union 504 180), (108, .union 504 193), (108, .union 504 194), (186, .union 504 196), (100, .union 504 212),
  (100, .union 504 228), (108, .union 504 273), (108, .union 504 274), (186, .union 504 276), (108, .union 504 289),
  (108, .union 504 290), (186, .union 504 292), (100, .union 504 308), (108, .union 504 321), (108, .union 504 322),
  (186, .union 504 324), (100, .union 504 340), (100, .union 504 356), (108, .union 504 385), (108, .union 504 386),
  (186, .union 504 388), (100, .union 504 404), (100, .union 504 420), (100, .union 504 452), (900, .known 511),
  (564, .known 510), (564, .known 509), (753, .known 507), (800, .known 503), (658, .fixed 499 true),
  (633, .fixed 505 false), (633, .fixed 506 false), (2578, .fixed 508 false), (5231, .fixed 504 true)]

def nineOuterRepairCase118_7 : NineOuterCase nineOuterRepairShape118 where
  d := 499
  a := (some 504)
  proof := .leaf nineOuterRepairLP118_7 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 499 (some 504)) nineOuterRepairLP118_7 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_8 : ShapeLPCombo 9 := [
  (12, .score 0), (6, .score 1), (9, .score 2), (16, .score 4), (16, .score 5),
  (16, .score 6), (12, .score 7), (10, .score 8), (27, .union 35 21), (13, .union 37 19),
  (31, .union 37 22), (76, .union 67 50), (36, .union 67 51), (70, .union 69 19), (13, .union 69 49),
  (39, .union 69 52), (34, .union 70 35), (39, .union 70 50), (64, .union 82 52), (36, .union 83 49),
  (18, .union 84 37), (6, .union 85 49), (6, .union 97 53), (12, .union 98 84), (36, .union 99 7),
  (21, .union 100 49), (82, .union 100 81), (183, .union 131 119), (160, .union 133 119), (204, .union 134 119),
  (136, .union 135 119), (110, .union 145 119), (155, .union 146 119), (73, .union 147 119), (131, .union 148 119),
  (42, .union 149 119), (100, .union 150 119), (110, .union 161 119), (155, .union 162 119), (73, .union 163 119),
  (131, .union 164 119), (42, .union 165 119), (100, .union 166 119), (82, .union 176 119), (36, .union 178 119),
  (6, .union 180 119), (110, .union 193 119), (155, .union 194 119), (73, .union 195 119), (131, .union 196 119),
  (42, .union 197 119), (100, .union 198 119), (82, .union 208 119), (36, .union 210 119), (6, .union 212 119),
  (82, .union 224 119), (36, .union 226 119), (6, .union 228 119), (200, .union 259 119), (176, .union 261 119),
  (221, .union 262 119), (158, .union 263 119), (127, .union 273 119), (171, .union 274 119), (94, .union 275 119),
  (148, .union 276 119), (64, .union 277 119), (121, .union 278 119), (127, .union 289 119), (171, .union 290 119),
  (94, .union 291 119), (148, .union 292 119), (64, .union 293 119), (121, .union 294 119), (98, .union 304 119),
  (58, .union 306 119), (27, .union 308 119), (127, .union 321 119), (171, .union 322 119), (94, .union 323 119),
  (148, .union 324 119), (64, .union 325 119), (121, .union 326 119), (98, .union 336 119), (58, .union 338 119),
  (27, .union 340 119), (98, .union 352 119), (58, .union 354 119), (27, .union 356 119), (33, .union 385 19),
  (19, .union 385 22), (70, .union 385 37), (32, .union 385 38), (62, .union 386 82), (59, .union 386 84),
  (78, .union 386 98), (100, .union 387 39), (30, .union 387 112), (70, .union 388 21), (55, .union 388 23),
  (14, .union 388 84), (37, .union 388 98), (100, .union 389 71), (12, .union 390 50), (64, .union 390 54),
  (35, .union 390 97), (23, .union 390 102), (23, .union 390 112), (21, .union 400 38), (5, .union 400 49),
  (101, .union 400 70), (33, .union 401 7), (3, .union 401 70), (94, .union 402 35), (64, .union 404 7),
  (126, .union 416 22), (30, .union 417 23), (6, .union 417 101), (35, .union 418 19), (34, .union 418 21),
  (9, .union 418 67), (15, .union 418 102), (15, .union 420 23), (8, .union 420 69), (40, .union 420 97),
  (71, .union 448 7), (55, .union 448 38), (3, .union 449 19), (33, .union 449 67), (68, .union 450 38),
  (26, .union 450 86), (37, .union 452 86), (26, .union 452 102), (900, .known 511), (588, .known 510),
  (697, .known 509), (640, .known 507), (800, .known 503), (2342, .fixed 247 false), (2965, .fixed 375 false),
  (468, .fixed 505 true), (6675, .fixed 119 true)]

def nineOuterRepairCase118_8 : NineOuterCase nineOuterRepairShape118 where
  d := 505
  a := (some 119)
  proof := .leaf nineOuterRepairLP118_8 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 505 (some 119)) nineOuterRepairLP118_8 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_9 : ShapeLPCombo 9 := [
  (14, .score 0), (10, .score 1), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (27, .union 67 49), (83, .union 82 35), (23, .union 97 82),
  (33, .union 98 81), (66, .union 131 97), (10, .union 131 98), (13, .union 146 35), (2, .union 162 67),
  (15, .union 162 112), (28, .union 176 35), (27, .union 176 161), (89, .union 193 162), (230, .union 243 7),
  (195, .union 243 21), (223, .union 243 22), (145, .union 243 23), (195, .union 243 37), (223, .union 243 38),
  (145, .union 243 39), (188, .union 243 52), (100, .union 243 53), (136, .union 243 54), (195, .union 243 69),
  (223, .union 243 70), (145, .union 243 71), (188, .union 243 84), (100, .union 243 85), (136, .union 243 86),
  (188, .union 243 100), (100, .union 243 101), (136, .union 243 102), (91, .union 243 116), (195, .union 243 133),
  (223, .union 243 134), (145, .union 243 135), (188, .union 243 148), (100, .union 243 149), (136, .union 243 150),
  (188, .union 243 164), (100, .union 243 165), (136, .union 243 166), (91, .union 243 180), (188, .union 243 196),
  (100, .union 243 197), (136, .union 243 198), (91, .union 243 212), (91, .union 243 228), (124, .union 259 243),
  (104, .union 261 146), (40, .union 261 194), (89, .union 262 145), (11, .union 262 162), (30, .union 262 208),
  (82, .union 262 224), (106, .union 263 50), (24, .union 263 98), (9, .union 263 163), (89, .union 273 243),
  (117, .union 274 243), (9, .union 275 243), (56, .union 276 81), (62, .union 276 161), (70, .union 276 194),
  (9, .union 278 99), (27, .union 278 176), (9, .union 278 195), (89, .union 289 243), (117, .union 290 243),
  (9, .union 291 243), (11, .union 292 50), (7, .union 292 194), (47, .union 292 208), (56, .union 292 277),
  (3, .union 293 19), (44, .union 294 277), (82, .union 304 243), (89, .union 321 243), (117, .union 322 243),
  (9, .union 323 243), (46, .union 324 19), (11, .union 324 82), (11, .union 324 98), (67, .union 324 112),
  (48, .union 324 131), (4, .union 324 208), (62, .union 325 19), (1, .union 325 294), (9, .union 326 83),
  (9, .union 326 147), (82, .union 336 243), (91, .union 340 294), (82, .union 352 243), (91, .union 356 278),
  (89, .union 385 243), (117, .union 386 243), (9, .union 387 243), (13, .union 388 19), (62, .union 388 49),
  (95, .union 388 67), (7, .union 388 308), (11, .union 388 326), (84, .union 389 308), (16, .union 389 326),
  (39, .union 390 98), (97, .union 390 293), (82, .union 400 243), (9, .union 404 51), (33, .union 404 261),
  (11, .union 404 262), (37, .union 404 325), (82, .union 416 243), (91, .union 420 326), (82, .union 448 243),
  (18, .union 452 261), (7, .union 452 263), (67, .union 452 292), (900, .known 511), (560, .known 510),
  (628, .known 509), (800, .known 507), (800, .known 503), (4921, .fixed 247 false), (776, .fixed 499 false),
  (548, .fixed 505 true), (7273, .fixed 243 true)]

def nineOuterRepairCase118_9 : NineOuterCase nineOuterRepairShape118 where
  d := 505
  a := (some 243)
  proof := .leaf nineOuterRepairLP118_9 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 505 (some 243)) nineOuterRepairLP118_9 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_10 : ShapeLPCombo 9 := [
  (4, .score 0), (10, .score 1), (10, .score 2), (15, .score 4), (15, .score 5),
  (15, .score 6), (15, .score 7), (15, .score 8), (55, .union 70 50), (22, .union 82 52),
  (45, .union 100 54), (95, .union 134 52), (7, .union 134 82), (62, .union 146 98), (72, .union 148 100),
  (45, .union 148 112), (27, .union 162 22), (42, .union 164 70), (115, .union 194 22), (45, .union 198 166),
  (21, .union 208 176), (4, .union 224 84), (230, .union 246 7), (195, .union 246 19), (195, .union 246 21),
  (145, .union 246 23), (195, .union 246 35), (195, .union 246 37), (145, .union 246 39), (160, .union 246 49),
  (100, .union 246 51), (100, .union 246 53), (195, .union 246 67), (195, .union 246 69), (145, .union 246 71),
  (160, .union 246 81), (100, .union 246 83), (100, .union 246 85), (160, .union 246 97), (100, .union 246 99),
  (100, .union 246 101), (55, .union 246 113), (195, .union 246 131), (195, .union 246 133), (145, .union 246 135),
  (160, .union 246 145), (100, .union 246 147), (100, .union 246 149), (160, .union 246 161), (100, .union 246 163),
  (100, .union 246 165), (55, .union 246 177), (160, .union 246 193), (100, .union 246 195), (100, .union 246 197),
  (55, .union 246 209), (55, .union 246 225), (17, .union 259 102), (61, .union 259 176), (117, .union 259 196),
  (49, .union 261 84), (45, .union 261 86), (56, .union 261 146), (44, .union 261 224), (153, .union 262 246),
  (7, .union 263 50), (45, .union 263 150), (2, .union 263 194), (27, .union 273 38), (117, .union 274 246),
  (56, .union 275 50), (117, .union 276 246), (45, .union 277 134), (45, .union 278 246), (88, .union 289 82),
  (56, .union 289 162), (16, .union 289 208), (117, .union 290 246), (36, .union 291 112), (5, .union 291 134),
  (33, .union 291 224), (117, .union 292 246), (56, .union 293 273), (45, .union 294 246), (82, .union 304 246),
  (55, .union 305 263), (29, .union 321 38), (56, .union 321 98), (75, .union 321 164), (117, .union 322 246),
  (10, .union 323 22), (34, .union 323 162), (56, .union 323 273), (117, .union 324 246), (44, .union 325 208),
  (1, .union 325 291), (45, .union 326 246), (82, .union 336 246), (82, .union 352 246), (28, .union 353 102),
  (26, .union 353 275), (96, .union 385 38), (64, .union 385 84), (117, .union 386 246), (56, .union 387 70),
  (44, .union 387 293), (117, .union 388 246), (21, .union 389 273), (24, .union 389 291), (55, .union 389 337),
  (45, .union 390 246), (82, .union 400 246), (55, .union 401 325), (82, .union 416 246), (36, .union 417 263),
  (18, .union 417 275), (82, .union 448 246), (55, .union 449 277), (900, .known 511), (731, .known 510),
  (628, .known 509), (628, .known 507), (800, .known 503), (4275, .fixed 247 false), (1123, .fixed 502 false),
  (397, .fixed 505 true), (6861, .fixed 246 true)]

def nineOuterRepairCase118_10 : NineOuterCase nineOuterRepairShape118 where
  d := 505
  a := (some 246)
  proof := .leaf nineOuterRepairLP118_10 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 505 (some 246)) nineOuterRepairLP118_10 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP118_11 : ShapeLPCombo 9 := [
  (14, .score 0), (10, .score 1), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (83, .union 82 37), (48, .union 85 39), (67, .union 98 21),
  (8, .union 112 7), (44, .union 112 53), (117, .union 133 50), (56, .union 133 53), (20, .union 146 37),
  (67, .union 162 23), (6, .union 194 85), (30, .union 194 112), (82, .union 194 176), (33, .union 197 21),
  (67, .union 197 39), (59, .union 208 7), (1, .union 208 85), (22, .union 208 133), (56, .union 224 69),
  (31, .union 261 82), (97, .union 261 146), (26, .union 261 224), (45, .union 263 85), (100, .union 263 149),
  (92, .union 274 37), (8, .union 274 98), (100, .union 277 101), (117, .union 290 135), (54, .union 293 71),
  (28, .union 293 135), (18, .union 293 274), (82, .union 304 7), (59, .union 322 21), (58, .union 322 165),
  (70, .union 325 23), (30, .union 325 39), (42, .union 336 165), (40, .union 336 261), (82, .union 352 7),
  (115, .union 386 69), (3, .union 386 82), (9, .union 389 23), (91, .union 389 71), (25, .union 400 69),
  (12, .union 400 162), (36, .union 416 21), (45, .union 416 400), (43, .union 448 98), (39, .union 448 162),
  (124, .union 498 19), (223, .union 498 22), (124, .union 498 35), (223, .union 498 38), (89, .union 498 49),
  (9, .union 498 51), (188, .union 498 52), (136, .union 498 54), (124, .union 498 67), (223, .union 498 70),
  (89, .union 498 81), (9, .union 498 83), (188, .union 498 84), (136, .union 498 86), (89, .union 498 97),
  (9, .union 498 99), (188, .union 498 100), (136, .union 498 102), (91, .union 498 116), (124, .union 498 131),
  (223, .union 498 134), (89, .union 498 145), (9, .union 498 147), (188, .union 498 148), (136, .union 498 150),
  (89, .union 498 161), (9, .union 498 163), (188, .union 498 164), (136, .union 498 166), (91, .union 498 180),
  (89, .union 498 193), (9, .union 498 195), (188, .union 498 196), (136, .union 498 198), (91, .union 498 212),
  (91, .union 498 228), (124, .union 498 259), (223, .union 498 262), (89, .union 498 273), (9, .union 498 275),
  (188, .union 498 276), (136, .union 498 278), (89, .union 498 289), (9, .union 498 291), (188, .union 498 292),
  (136, .union 498 294), (91, .union 498 308), (89, .union 498 321), (9, .union 498 323), (188, .union 498 324),
  (136, .union 498 326), (91, .union 498 340), (91, .union 498 356), (89, .union 498 385), (9, .union 498 387),
  (188, .union 498 388), (136, .union 498 390), (91, .union 498 404), (91, .union 498 420), (91, .union 498 452),
  (900, .known 511), (560, .known 510), (628, .known 509), (800, .known 507), (800, .known 503),
  (901, .fixed 499 false), (4780, .fixed 502 false), (548, .fixed 505 true), (7285, .fixed 498 true)]

def nineOuterRepairCase118_11 : NineOuterCase nineOuterRepairShape118 where
  d := 505
  a := (some 498)
  proof := .leaf nineOuterRepairLP118_11 (lpPass_from_nineFast nineOuterRepairShape118 (shapeKnown 9 nineOuterRepairShape118)
    (outerFixed nineOuterRepairShape118 505 (some 498)) nineOuterRepairLP118_11 nineOuterRepairMask118 nineOuterRepairMask118OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
