import CardinalityNineOuterRepair95Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP95_0 : ShapeLPCombo 9 := [
  (12, .score 0), (12, .score 1), (16, .score 3), (16, .score 4), (16, .score 5),
  (8, .score 6), (8, .score 7), (12, .score 8), (95, .union 35 26), (26, .union 56 35),
  (21, .union 193 19), (49, .union 193 50), (44, .union 193 56), (62, .union 194 42), (46, .union 194 50),
  (6, .union 200 195), (15, .union 201 194), (29, .union 202 19), (81, .union 208 11), (38, .union 209 202),
  (43, .union 216 194), (5, .union 216 195), (19, .union 216 210), (21, .union 224 195), (37, .union 224 201),
  (25, .union 225 201), (62, .union 225 209), (13, .union 225 210), (16, .union 226 210), (67, .union 240 195),
  (33, .union 259 202), (115, .union 259 224), (28, .union 265 19), (85, .union 266 193), (33, .union 267 195),
  (121, .union 273 200), (46, .union 274 200), (33, .union 275 194), (90, .union 280 41), (15, .union 289 266),
  (76, .union 289 274), (2, .union 290 201), (21, .union 290 210), (93, .union 290 265), (5, .union 290 280),
  (33, .union 291 208), (39, .union 296 208), (94, .union 304 25), (1, .union 304 195), (173, .union 315 67),
  (147, .union 315 73), (147, .union 315 74), (67, .union 315 75), (147, .union 315 81), (147, .union 315 82),
  (67, .union 315 83), (121, .union 315 88), (33, .union 315 89), (33, .union 315 90), (147, .union 315 97),
  (147, .union 315 98), (67, .union 315 99), (121, .union 315 104), (33, .union 315 105), (33, .union 315 106),
  (121, .union 315 112), (33, .union 315 113), (33, .union 315 114), (173, .union 315 131), (147, .union 315 137),
  (147, .union 315 138), (67, .union 315 139), (147, .union 315 145), (147, .union 315 146), (67, .union 315 147),
  (121, .union 315 152), (33, .union 315 153), (33, .union 315 154), (147, .union 315 161), (147, .union 315 162),
  (67, .union 315 163), (121, .union 315 168), (33, .union 315 169), (33, .union 315 170), (121, .union 315 176),
  (33, .union 315 177), (33, .union 315 178), (173, .union 321 315), (173, .union 322 315), (100, .union 323 315),
  (147, .union 328 315), (67, .union 329 315), (67, .union 330 315), (147, .union 336 315), (67, .union 337 315),
  (67, .union 338 315), (33, .union 344 315), (147, .union 352 315), (67, .union 353 315), (67, .union 354 315),
  (33, .union 360 315), (33, .union 368 315), (173, .union 385 315), (173, .union 386 315), (100, .union 387 315),
  (147, .union 392 315), (67, .union 393 315), (67, .union 394 315), (147, .union 400 315), (67, .union 401 315),
  (67, .union 402 315), (33, .union 408 315), (147, .union 416 315), (67, .union 417 315), (67, .union 418 315),
  (33, .union 424 315), (33, .union 432 315), (40, .union 448 11), (42, .union 448 19), (95, .union 448 49),
  (21, .union 448 266), (5, .union 449 41), (21, .union 449 201), (9, .union 449 210), (76, .union 449 226),
  (1, .union 450 25), (33, .union 450 42), (21, .union 450 210), (56, .union 450 296), (8, .union 456 226),
  (30, .union 456 289), (62, .union 464 456), (19, .union 480 208), (21, .union 480 449), (21, .union 480 450),
  (38, .union 480 464), (900, .known 511), (595, .known 510), (595, .known 509), (800, .known 507),
  (519, .fixed 251 true), (2633, .fixed 379 false), (2633, .fixed 443 false), (6800, .fixed 315 true)]

def nineOuterRepairCase95_0 : NineOuterCase nineOuterRepairShape95 where
  d := 251
  a := (some 315)
  proof := .leaf nineOuterRepairLP95_0 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 251 (some 315)) nineOuterRepairLP95_0 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP95_1 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (14, .score 8), (106, .union 73 49), (56, .union 104 81), (11, .union 131 49),
  (82, .union 131 56), (11, .union 131 73), (67, .union 131 88), (26, .union 131 104), (64, .union 138 112),
  (56, .union 146 41), (2, .union 162 97), (42, .union 195 41), (1, .union 195 112), (11, .union 210 131),
  (67, .union 210 202), (1, .union 226 146), (9, .union 226 195), (24, .union 226 202), (42, .union 265 81),
  (82, .union 265 162), (19, .union 273 41), (105, .union 273 194), (89, .union 280 162), (9, .union 281 162),
  (124, .union 289 138), (6, .union 296 162), (83, .union 296 194), (9, .union 297 97), (15, .union 304 88),
  (6, .union 304 131), (11, .union 304 195), (57, .union 304 226), (9, .union 305 131), (117, .union 321 25),
  (7, .union 321 112), (8, .union 328 163), (81, .union 328 170), (9, .union 329 139), (27, .union 336 139),
  (42, .union 336 146), (19, .union 336 163), (9, .union 337 163), (89, .union 352 146), (9, .union 353 147),
  (223, .union 377 11), (223, .union 377 19), (188, .union 377 26), (136, .union 377 27), (223, .union 377 35),
  (188, .union 377 42), (136, .union 377 43), (188, .union 377 50), (136, .union 377 51), (91, .union 377 58),
  (223, .union 377 67), (188, .union 377 74), (136, .union 377 75), (188, .union 377 82), (136, .union 377 83),
  (91, .union 377 90), (188, .union 377 98), (136, .union 377 99), (91, .union 377 106), (91, .union 377 114),
  (117, .union 377 137), (117, .union 377 145), (82, .union 377 152), (117, .union 377 161), (82, .union 377 168),
  (82, .union 377 176), (117, .union 377 193), (82, .union 377 200), (82, .union 377 208), (82, .union 377 224),
  (230, .union 377 259), (195, .union 377 266), (145, .union 377 267), (195, .union 377 274), (145, .union 377 275),
  (100, .union 377 282), (195, .union 377 290), (145, .union 377 291), (100, .union 377 298), (100, .union 377 306),
  (195, .union 377 322), (145, .union 377 323), (100, .union 377 330), (100, .union 377 338), (100, .union 377 354),
  (124, .union 385 377), (106, .union 386 97), (10, .union 386 112), (56, .union 386 154), (10, .union 386 170),
  (13, .union 386 210), (19, .union 387 81), (35, .union 387 154), (91, .union 387 178), (89, .union 392 377),
  (9, .union 393 377), (27, .union 394 147), (73, .union 394 195), (89, .union 400 377), (9, .union 401 377),
  (100, .union 402 139), (89, .union 416 377), (9, .union 417 377), (100, .union 418 147), (89, .union 448 377),
  (9, .union 449 377), (100, .union 450 163), (900, .known 511), (628, .known 510), (800, .known 509),
  (800, .known 507), (488, .fixed 251 true), (4921, .fixed 379 false), (776, .fixed 505 false), (7273, .fixed 377 true)]

def nineOuterRepairCase95_1 : NineOuterCase nineOuterRepairShape95 where
  d := 251
  a := (some 377)
  proof := .leaf nineOuterRepairLP95_1 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 251 (some 377)) nineOuterRepairLP95_1 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP95_2 : ShapeLPCombo 9 := [
  (14, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (10, .score 8), (56, .union 75 27), (56, .union 83 51), (70, .union 88 35),
  (56, .union 104 11), (82, .union 168 67), (25, .union 176 35), (26, .union 176 67), (31, .union 176 131),
  (44, .union 195 83), (35, .union 200 11), (37, .union 200 152), (9, .union 208 19), (8, .union 208 200),
  (24, .union 224 19), (31, .union 224 131), (12, .union 259 88), (82, .union 259 112), (44, .union 259 152),
  (1, .union 259 200), (65, .union 259 208), (27, .union 259 224), (100, .union 267 99), (64, .union 275 56),
  (26, .union 275 104), (56, .union 275 195), (100, .union 280 35), (8, .union 296 67), (61, .union 296 131),
  (44, .union 304 75), (73, .union 304 131), (44, .union 323 27), (100, .union 323 139), (40, .union 328 19),
  (77, .union 328 291), (44, .union 336 51), (73, .union 336 147), (100, .union 352 163), (17, .union 352 280),
  (100, .union 387 43), (45, .union 387 296), (116, .union 392 19), (1, .union 392 323), (45, .union 400 267),
  (68, .union 400 291), (4, .union 400 296), (6, .union 416 19), (18, .union 416 56), (79, .union 416 67),
  (14, .union 416 147), (104, .union 448 11), (13, .union 448 147), (188, .union 504 25), (89, .union 504 26),
  (188, .union 504 41), (89, .union 504 42), (188, .union 504 49), (89, .union 504 50), (91, .union 504 57),
  (188, .union 504 73), (89, .union 504 74), (188, .union 504 81), (89, .union 504 82), (91, .union 504 89),
  (188, .union 504 97), (89, .union 504 98), (91, .union 504 105), (91, .union 504 113), (188, .union 504 137),
  (89, .union 504 138), (188, .union 504 145), (89, .union 504 146), (91, .union 504 153), (188, .union 504 161),
  (89, .union 504 162), (91, .union 504 169), (91, .union 504 177), (188, .union 504 193), (89, .union 504 194),
  (91, .union 504 201), (91, .union 504 209), (91, .union 504 225), (223, .union 504 265), (124, .union 504 266),
  (223, .union 504 273), (124, .union 504 274), (136, .union 504 281), (9, .union 504 282), (223, .union 504 289),
  (124, .union 504 290), (136, .union 504 297), (9, .union 504 298), (136, .union 504 305), (9, .union 504 306),
  (223, .union 504 321), (124, .union 504 322), (136, .union 504 329), (9, .union 504 330), (136, .union 504 337),
  (9, .union 504 338), (136, .union 504 353), (9, .union 504 354), (223, .union 504 385), (124, .union 504 386),
  (136, .union 504 393), (9, .union 504 394), (136, .union 504 401), (9, .union 504 402), (136, .union 504 417),
  (9, .union 504 418), (136, .union 504 449), (9, .union 504 450), (900, .known 511), (800, .known 510),
  (560, .known 509), (800, .known 507), (548, .fixed 251 true), (4780, .fixed 505 false), (901, .fixed 506 false),
  (7285, .fixed 504 true)]

def nineOuterRepairCase95_2 : NineOuterCase nineOuterRepairShape95 where
  d := 251
  a := (some 504)
  proof := .leaf nineOuterRepairLP95_2 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 251 (some 504)) nineOuterRepairLP95_2 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP95_3 : ShapeLPCombo 9 := [
  (10, .score 0), (6, .score 1), (15, .score 3), (15, .score 4), (15, .score 5),
  (15, .score 6), (10, .score 7), (13, .score 8), (16, .union 35 25), (66, .union 35 26),
  (16, .union 67 41), (65, .union 67 42), (69, .union 73 49), (38, .union 73 56), (48, .union 81 35),
  (9, .union 81 41), (78, .union 82 11), (1, .union 82 42), (3, .union 82 75), (24, .union 97 19),
  (50, .union 97 88), (44, .union 98 56), (33, .union 98 58), (4, .union 98 81), (6, .union 98 83),
  (25, .union 104 26), (11, .union 104 49), (45, .union 112 104), (33, .union 114 90), (214, .union 131 123),
  (153, .union 137 123), (178, .union 138 123), (124, .union 139 123), (153, .union 145 123), (178, .union 146 123),
  (124, .union 147 123), (117, .union 152 123), (45, .union 153 123), (79, .union 154 123), (153, .union 161 123),
  (178, .union 162 123), (124, .union 163 123), (117, .union 168 123), (45, .union 169 123), (79, .union 170 123),
  (117, .union 176 123), (45, .union 177 123), (79, .union 178 123), (153, .union 193 123), (178, .union 194 123),
  (124, .union 195 123), (117, .union 200 123), (45, .union 201 123), (79, .union 202 123), (117, .union 208 123),
  (45, .union 209 123), (79, .union 210 123), (117, .union 224 123), (45, .union 225 123), (79, .union 226 123),
  (195, .union 259 123), (134, .union 265 123), (160, .union 266 123), (100, .union 267 123), (134, .union 273 123),
  (160, .union 274 123), (100, .union 275 123), (98, .union 280 123), (21, .union 281 123), (55, .union 282 123),
  (134, .union 289 123), (160, .union 290 123), (100, .union 291 123), (98, .union 296 123), (21, .union 297 123),
  (55, .union 298 123), (98, .union 304 123), (21, .union 305 123), (55, .union 306 123), (134, .union 321 123),
  (160, .union 322 123), (100, .union 323 123), (98, .union 328 123), (21, .union 329 123), (55, .union 330 123),
  (98, .union 336 123), (21, .union 337 123), (55, .union 338 123), (98, .union 352 123), (21, .union 353 123),
  (55, .union 354 123), (123, .union 385 50), (46, .union 385 74), (16, .union 386 42), (56, .union 386 74),
  (32, .union 386 88), (56, .union 386 98), (36, .union 386 112), (79, .union 387 27), (33, .union 387 43),
  (34, .union 387 75), (37, .union 392 49), (97, .union 392 67), (28, .union 393 35), (38, .union 393 51),
  (27, .union 394 25), (39, .union 394 82), (33, .union 394 106), (90, .union 400 41), (43, .union 400 97),
  (10, .union 401 73), (57, .union 401 81), (100, .union 402 11), (21, .union 408 42), (52, .union 416 26),
  (40, .union 416 42), (42, .union 416 74), (26, .union 417 43), (41, .union 417 51), (21, .union 418 19),
  (79, .union 418 99), (2, .union 424 41), (20, .union 424 43), (21, .union 432 35), (134, .union 448 19),
  (67, .union 449 25), (8, .union 450 25), (20, .union 450 50), (72, .union 450 83), (21, .union 456 82),
  (21, .union 464 75), (21, .union 480 75), (900, .known 511), (628, .known 510), (691, .known 509),
  (800, .known 507), (2976, .fixed 251 false), (2263, .fixed 379 false), (604, .fixed 505 true), (6598, .fixed 123 true)]

def nineOuterRepairCase95_3 : NineOuterCase nineOuterRepairShape95 where
  d := 505
  a := (some 123)
  proof := .leaf nineOuterRepairLP95_3 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 505 (some 123)) nineOuterRepairLP95_3 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP95_4 : ShapeLPCombo 9 := [
  (9, .score 1), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (101, .union 74 50), (45, .union 104 88), (9, .union 106 88),
  (124, .union 146 98), (27, .union 152 88), (18, .union 176 82), (9, .union 178 154), (9, .union 194 50),
  (22, .union 200 162), (45, .union 208 176), (9, .union 226 202), (230, .union 250 11), (230, .union 250 19),
  (188, .union 250 25), (145, .union 250 27), (230, .union 250 35), (188, .union 250 41), (145, .union 250 43),
  (188, .union 250 49), (145, .union 250 51), (91, .union 250 57), (230, .union 250 67), (188, .union 250 73),
  (145, .union 250 75), (188, .union 250 81), (145, .union 250 83), (91, .union 250 89), (188, .union 250 97),
  (145, .union 250 99), (91, .union 250 105), (91, .union 250 113), (230, .union 250 131), (188, .union 250 137),
  (145, .union 250 139), (188, .union 250 145), (145, .union 250 147), (91, .union 250 153), (188, .union 250 161),
  (145, .union 250 163), (91, .union 250 169), (91, .union 250 177), (188, .union 250 193), (145, .union 250 195),
  (91, .union 250 201), (91, .union 250 209), (91, .union 250 225), (33, .union 259 56), (82, .union 259 112),
  (33, .union 259 168), (82, .union 259 224), (55, .union 265 152), (18, .union 265 176), (115, .union 265 194),
  (124, .union 266 250), (48, .union 273 56), (23, .union 273 74), (53, .union 273 138), (8, .union 273 200),
  (36, .union 273 208), (124, .union 274 250), (82, .union 280 250), (9, .union 282 250), (42, .union 289 26),
  (9, .union 289 58), (36, .union 289 104), (48, .union 289 168), (52, .union 289 200), (124, .union 290 250),
  (9, .union 291 114), (8, .union 291 281), (82, .union 296 250), (77, .union 297 275), (9, .union 298 250),
  (82, .union 304 250), (9, .union 306 250), (71, .union 321 138), (102, .union 321 162), (14, .union 321 297),
  (124, .union 322 250), (124, .union 323 42), (9, .union 323 90), (12, .union 323 281), (82, .union 328 250),
  (91, .union 329 305), (9, .union 330 250), (82, .union 336 250), (9, .union 338 250), (82, .union 352 250),
  (69, .union 353 275), (9, .union 354 250), (82, .union 385 26), (106, .union 385 82), (124, .union 386 250),
  (14, .union 387 50), (9, .union 387 170), (9, .union 387 210), (91, .union 387 337), (22, .union 387 353),
  (82, .union 392 250), (91, .union 393 291), (9, .union 394 250), (82, .union 400 250), (53, .union 401 267),
  (38, .union 401 291), (9, .union 402 250), (82, .union 416 250), (73, .union 417 267), (18, .union 417 273),
  (9, .union 418 250), (82, .union 448 250), (20, .union 449 267), (71, .union 449 281), (9, .union 450 250),
  (900, .known 511), (800, .known 510), (645, .known 509), (800, .known 507), (4921, .fixed 251 false),
  (564, .fixed 505 true), (830, .fixed 506 false), (7327, .fixed 250 true)]

def nineOuterRepairCase95_4 : NineOuterCase nineOuterRepairShape95 where
  d := 505
  a := (some 250)
  proof := .leaf nineOuterRepairLP95_4 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 505 (some 250)) nineOuterRepairLP95_4 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP95_5 : ShapeLPCombo 9 := [
  (8, .score 0), (8, .score 1), (16, .score 3), (16, .score 4), (16, .score 5),
  (14, .score 6), (13, .score 7), (10, .score 8), (67, .union 56 27), (43, .union 67 25),
  (58, .union 67 49), (76, .union 73 35), (88, .union 74 50), (70, .union 81 41), (33, .union 82 11),
  (18, .union 83 51), (74, .union 97 25), (74, .union 98 88), (19, .union 105 89), (52, .union 112 104),
  (200, .union 131 123), (145, .union 137 123), (145, .union 138 123), (100, .union 139 123), (145, .union 145 123),
  (145, .union 146 123), (100, .union 147 123), (90, .union 152 123), (29, .union 153 123), (29, .union 154 123),
  (145, .union 161 123), (145, .union 162 123), (100, .union 163 123), (90, .union 168 123), (29, .union 169 123),
  (29, .union 170 123), (90, .union 176 123), (29, .union 177 123), (29, .union 178 123), (160, .union 193 123),
  (160, .union 194 123), (119, .union 195 123), (105, .union 200 123), (48, .union 201 123), (48, .union 202 123),
  (105, .union 208 123), (48, .union 209 123), (48, .union 210 123), (105, .union 224 123), (48, .union 225 123),
  (48, .union 226 123), (217, .union 259 123), (162, .union 265 123), (162, .union 266 123), (122, .union 267 123),
  (162, .union 273 123), (162, .union 274 123), (122, .union 275 123), (107, .union 280 123), (52, .union 281 123),
  (52, .union 282 123), (162, .union 289 123), (162, .union 290 123), (122, .union 291 123), (107, .union 296 123),
  (52, .union 297 123), (52, .union 298 123), (107, .union 304 123), (52, .union 305 123), (52, .union 306 123),
  (177, .union 321 123), (177, .union 322 123), (141, .union 323 123), (122, .union 328 123), (71, .union 329 123),
  (71, .union 330 123), (122, .union 336 123), (71, .union 337 123), (71, .union 338 123), (122, .union 352 123),
  (71, .union 353 123), (71, .union 354 123), (36, .union 385 26), (41, .union 385 74), (63, .union 385 97),
  (45, .union 385 99), (86, .union 386 42), (28, .union 386 50), (7, .union 386 74), (63, .union 386 82),
  (24, .union 387 43), (65, .union 387 49), (25, .union 387 73), (19, .union 387 113), (19, .union 387 114),
  (86, .union 392 26), (37, .union 392 82), (7, .union 392 98), (47, .union 393 43), (11, .union 393 67),
  (23, .union 393 81), (8, .union 394 19), (73, .union 394 75), (9, .union 400 35), (36, .union 400 42),
  (55, .union 400 98), (30, .union 400 112), (4, .union 401 27), (8, .union 401 35), (52, .union 401 51),
  (17, .union 401 75), (81, .union 402 35), (3, .union 408 35), (8, .union 408 88), (130, .union 416 11),
  (14, .union 417 11), (67, .union 417 67), (13, .union 418 67), (19, .union 418 90), (30, .union 418 104),
  (19, .union 418 106), (139, .union 448 19), (6, .union 448 50), (52, .union 449 41), (43, .union 449 81),
  (4, .union 449 82), (5, .union 450 25), (35, .union 450 73), (15, .union 450 83), (45, .union 450 99),
  (10, .union 451 424), (10, .union 451 432), (27, .union 456 83), (2, .union 456 451), (29, .union 464 83),
  (29, .union 480 19), (900, .known 511), (664, .known 510), (664, .known 509), (800, .known 507),
  (2308, .fixed 251 false), (2966, .fixed 379 false), (460, .fixed 508 true), (6638, .fixed 123 true)]

def nineOuterRepairCase95_5 : NineOuterCase nineOuterRepairShape95 where
  d := 508
  a := (some 123)
  proof := .leaf nineOuterRepairLP95_5 (lpPass_from_nineFast nineOuterRepairShape95 (shapeKnown 9 nineOuterRepairShape95)
    (outerFixed nineOuterRepairShape95 508 (some 123)) nineOuterRepairLP95_5 nineOuterRepairMask95 nineOuterRepairMask95OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
