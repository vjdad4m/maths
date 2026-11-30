import CardinalityNineOuterRepair55Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP55_0 : ShapeLPCombo 9 := [
  (10, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (4, .score 6), (15, .score 7), (10, .score 8), (46, .union 37 28), (56, .union 193 13),
  (49, .union 193 37), (23, .union 193 41), (56, .union 193 49), (21, .union 196 41), (27, .union 196 49),
  (82, .union 196 52), (32, .union 224 41), (2, .union 225 25), (55, .union 225 216), (35, .union 232 209),
  (29, .union 240 196), (22, .union 240 204), (94, .union 261 200), (36, .union 265 21), (22, .union 265 37),
  (95, .union 265 208), (82, .union 268 56), (21, .union 268 208), (35, .union 273 28), (82, .union 276 44),
  (34, .union 276 49), (72, .union 280 224), (45, .union 280 269), (11, .union 281 193), (66, .union 289 200),
  (53, .union 289 201), (34, .union 289 281), (62, .union 292 13), (56, .union 292 224), (44, .union 296 208),
  (73, .union 296 273), (6, .union 297 204), (39, .union 297 261), (81, .union 304 21), (15, .union 304 25),
  (7, .union 304 232), (14, .union 304 268), (3, .union 305 240), (195, .union 317 69), (195, .union 317 73),
  (160, .union 317 76), (100, .union 317 77), (195, .union 317 81), (160, .union 317 84), (100, .union 317 85),
  (160, .union 317 88), (100, .union 317 89), (55, .union 317 92), (195, .union 317 97), (160, .union 317 100),
  (100, .union 317 101), (160, .union 317 104), (100, .union 317 105), (55, .union 317 108), (160, .union 317 112),
  (100, .union 317 113), (55, .union 317 116), (55, .union 317 120), (117, .union 317 133), (117, .union 317 137),
  (82, .union 317 140), (117, .union 317 145), (82, .union 317 148), (82, .union 317 152), (117, .union 317 161),
  (82, .union 317 164), (82, .union 317 168), (82, .union 317 176), (230, .union 321 317), (195, .union 324 317),
  (145, .union 325 317), (195, .union 328 317), (145, .union 329 317), (100, .union 332 317), (195, .union 336 317),
  (145, .union 337 317), (100, .union 340 317), (100, .union 344 317), (195, .union 352 317), (145, .union 353 317),
  (100, .union 356 317), (100, .union 360 317), (100, .union 368 317), (153, .union 385 317), (117, .union 388 317),
  (45, .union 389 317), (117, .union 392 317), (45, .union 393 317), (117, .union 400 317), (45, .union 401 317),
  (117, .union 416 317), (45, .union 417 317), (100, .union 448 25), (40, .union 448 41), (55, .union 448 212),
  (12, .union 449 232), (45, .union 449 277), (45, .union 449 293), (42, .union 449 305), (12, .union 452 201),
  (43, .union 452 225), (44, .union 452 273), (1, .union 452 276), (100, .union 456 197), (26, .union 464 204),
  (55, .union 464 228), (20, .union 464 261), (35, .union 480 201), (65, .union 480 209), (900, .known 511),
  (628, .known 510), (800, .known 509), (548, .fixed 253 true), (4275, .fixed 381 false), (1123, .fixed 445 false),
  (6861, .fixed 317 true)]

def nineOuterRepairCase55_0 : NineOuterCase nineOuterRepairShape55 where
  d := 253
  a := (some 317)
  proof := .leaf nineOuterRepairLP55_0 (lpPass_from_nineFast nineOuterRepairShape55 (shapeKnown 9 nineOuterRepairShape55)
    (outerFixed nineOuterRepairShape55 253 (some 317)) nineOuterRepairLP55_0 nineOuterRepairMask55 nineOuterRepairMask55OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP55_1 : ShapeLPCombo 9 := [
  (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5), (15, .score 6),
  (14, .score 7), (10, .score 8), (14, .union 100 56), (46, .union 133 56), (73, .union 137 112),
  (78, .union 161 88), (7, .union 193 28), (21, .union 193 56), (36, .union 193 84), (3, .union 193 88),
  (7, .union 197 145), (45, .union 201 165), (5, .union 209 137), (10, .union 209 165), (47, .union 209 201),
  (100, .union 225 153), (60, .union 268 52), (58, .union 268 145), (117, .union 276 137), (31, .union 280 133),
  (86, .union 280 193), (11, .union 296 76), (63, .union 296 145), (75, .union 304 28), (42, .union 304 193),
  (49, .union 324 44), (68, .union 324 145), (117, .union 328 292), (117, .union 336 161), (117, .union 352 133),
  (188, .union 380 13), (188, .union 380 21), (188, .union 380 25), (91, .union 380 29), (188, .union 380 37),
  (188, .union 380 41), (91, .union 380 45), (188, .union 380 49), (91, .union 380 53), (91, .union 380 57),
  (188, .union 380 69), (188, .union 380 73), (91, .union 380 77), (188, .union 380 81), (91, .union 380 85),
  (91, .union 380 89), (188, .union 380 97), (91, .union 380 101), (91, .union 380 105), (91, .union 380 113),
  (89, .union 380 140), (89, .union 380 148), (89, .union 380 152), (89, .union 380 164), (89, .union 380 168),
  (89, .union 380 176), (89, .union 380 196), (89, .union 380 200), (89, .union 380 208), (89, .union 380 224),
  (223, .union 380 261), (223, .union 380 265), (136, .union 380 269), (223, .union 380 273), (136, .union 380 277),
  (136, .union 380 281), (223, .union 380 289), (136, .union 380 293), (136, .union 380 297), (136, .union 380 305),
  (223, .union 380 321), (136, .union 380 325), (136, .union 380 329), (136, .union 380 337), (136, .union 380 353),
  (32, .union 385 44), (71, .union 385 76), (45, .union 385 84), (82, .union 385 104), (124, .union 388 380),
  (45, .union 389 100), (100, .union 389 169), (124, .union 392 380), (45, .union 393 165), (100, .union 393 177),
  (9, .union 396 380), (124, .union 400 380), (9, .union 401 112), (93, .union 401 197), (43, .union 401 296),
  (9, .union 404 380), (9, .union 408 380), (124, .union 416 380), (100, .union 417 149), (8, .union 417 201),
  (38, .union 417 209), (9, .union 420 380), (9, .union 424 380), (9, .union 432 380), (124, .union 448 380),
  (22, .union 449 52), (1, .union 449 88), (22, .union 449 100), (100, .union 449 141), (9, .union 452 380),
  (9, .union 456 380), (9, .union 464 380), (9, .union 480 380), (900, .known 511), (800, .known 510),
  (800, .known 509), (548, .fixed 253 true), (4780, .fixed 381 false), (901, .fixed 508 false), (7285, .fixed 380 true)]

def nineOuterRepairCase55_1 : NineOuterCase nineOuterRepairShape55 where
  d := 253
  a := (some 380)
  proof := .leaf nineOuterRepairLP55_1 (lpPass_from_nineFast nineOuterRepairShape55 (shapeKnown 9 nineOuterRepairShape55)
    (outerFixed nineOuterRepairShape55 253 (some 380)) nineOuterRepairLP55_1 nineOuterRepairMask55 nineOuterRepairMask55OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP55_2 : ShapeLPCombo 9 := [
  (1, .score 0), (15, .score 2), (15, .score 3), (15, .score 4), (15, .score 5),
  (15, .score 6), (10, .score 7), (13, .score 8), (79, .union 37 25), (45, .union 44 28),
  (41, .union 69 53), (50, .union 73 21), (79, .union 73 37), (36, .union 76 44), (36, .union 76 52),
  (29, .union 77 29), (2, .union 81 37), (6, .union 84 52), (76, .union 84 56), (6, .union 88 52),
  (6, .union 88 56), (67, .union 97 25), (3, .union 100 28), (70, .union 100 88), (7, .union 101 49),
  (33, .union 104 28), (9, .union 104 100), (33, .union 112 52), (9, .union 112 76), (39, .union 112 104),
  (30, .union 113 21), (12, .union 113 73), (215, .union 133 125), (215, .union 137 125), (117, .union 140 125),
  (126, .union 141 125), (215, .union 145 125), (117, .union 148 125), (126, .union 149 125), (117, .union 152 125),
  (126, .union 153 125), (215, .union 161 125), (117, .union 164 125), (126, .union 165 125), (117, .union 168 125),
  (126, .union 169 125), (117, .union 176 125), (126, .union 177 125), (215, .union 193 125), (117, .union 196 125),
  (126, .union 197 125), (117, .union 200 125), (126, .union 201 125), (117, .union 208 125), (126, .union 209 125),
  (117, .union 224 125), (126, .union 225 125), (195, .union 261 125), (195, .union 265 125), (97, .union 268 125),
  (100, .union 269 125), (195, .union 273 125), (97, .union 276 125), (100, .union 277 125), (97, .union 280 125),
  (100, .union 281 125), (195, .union 289 125), (97, .union 292 125), (100, .union 293 125), (97, .union 296 125),
  (100, .union 297 125), (97, .union 304 125), (100, .union 305 125), (195, .union 321 125), (97, .union 324 125),
  (100, .union 325 125), (97, .union 328 125), (100, .union 329 125), (97, .union 336 125), (100, .union 337 125),
  (97, .union 352 125), (100, .union 353 125), (37, .union 385 29), (81, .union 385 45), (74, .union 385 101),
  (39, .union 385 113), (52, .union 388 41), (80, .union 388 81), (33, .union 389 49), (113, .union 389 97),
  (81, .union 392 21), (13, .union 392 49), (39, .union 392 81), (113, .union 393 69), (32, .union 393 77),
  (19, .union 396 77), (87, .union 400 13), (20, .union 400 41), (26, .union 400 69), (2, .union 401 29),
  (81, .union 401 57), (61, .union 401 89), (2, .union 401 105), (19, .union 404 49), (19, .union 408 89),
  (74, .union 416 13), (59, .union 416 81), (14, .union 417 25), (13, .union 417 29), (40, .union 417 53),
  (79, .union 417 105), (19, .union 420 73), (19, .union 424 73), (19, .union 432 13), (24, .union 448 41),
  (108, .union 448 49), (65, .union 449 41), (81, .union 449 85), (19, .union 452 37), (19, .union 456 41),
  (19, .union 464 21), (19, .union 480 25), (900, .known 511), (781, .known 510), (800, .known 509),
  (3004, .fixed 253 false), (2395, .fixed 381 false), (683, .fixed 508 true), (6752, .fixed 125 true)]

def nineOuterRepairCase55_2 : NineOuterCase nineOuterRepairShape55 where
  d := 508
  a := (some 125)
  proof := .leaf nineOuterRepairLP55_2 (lpPass_from_nineFast nineOuterRepairShape55 (shapeKnown 9 nineOuterRepairShape55)
    (outerFixed nineOuterRepairShape55 508 (some 125)) nineOuterRepairLP55_2 nineOuterRepairMask55 nineOuterRepairMask55OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
