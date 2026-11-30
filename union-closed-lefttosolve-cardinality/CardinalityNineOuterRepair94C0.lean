import CardinalityNineOuterRepair94Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP94_0 : ShapeLPCombo 9 := [
  (4, .score 0), (26, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (15, .score 7), (11, .score 8), (13, .union 52 49), (1, .union 81 70), (4, .union 113 23),
  (61, .union 113 71), (36, .union 133 97), (29, .union 135 49), (26, .union 135 81), (13, .union 145 38),
  (75, .union 145 97), (10, .union 161 21), (62, .union 177 21), (52, .union 193 7), (33, .union 193 69),
  (52, .union 208 133), (16, .union 208 135), (20, .union 208 161), (13, .union 209 148), (41, .union 224 37),
  (28, .union 225 69), (2, .union 225 166), (77, .union 261 161), (124, .union 262 49), (18, .union 262 161),
  (48, .union 273 37), (54, .union 273 97), (62, .union 273 134), (13, .union 273 196), (38, .union 276 81),
  (17, .union 289 21), (28, .union 289 69), (54, .union 289 134), (54, .union 289 193), (56, .union 304 7),
  (12, .union 304 38), (48, .union 304 224), (13, .union 305 100), (3, .union 305 135), (38, .union 305 292),
  (35, .union 305 294), (91, .union 321 38), (89, .union 321 176), (11, .union 321 263), (26, .union 326 193),
  (9, .union 326 305), (115, .union 336 70), (96, .union 337 23), (2, .union 337 150), (77, .union 352 145),
  (69, .union 353 39), (26, .union 353 135), (3, .union 353 177), (11, .union 385 7), (54, .union 385 22),
  (31, .union 385 39), (39, .union 385 71), (54, .union 385 81), (2, .union 385 86), (38, .union 388 289),
  (35, .union 390 225), (40, .union 400 161), (38, .union 400 261), (38, .union 400 352), (98, .union 401 263),
  (26, .union 416 81), (89, .union 416 112), (19, .union 417 81), (13, .union 417 84), (52, .union 417 209),
  (15, .union 417 273), (62, .union 448 22), (13, .union 448 164), (2, .union 448 198), (38, .union 448 324),
  (74, .union 449 7), (24, .union 449 263), (900, .known 511), (734, .known 510), (800, .known 509),
  (800, .known 503), (533, .fixed 247 true)]

def nineOuterRepairCase94_0 : NineOuterCase nineOuterRepairShape94 where
  d := 247
  a := none
  proof := .leaf nineOuterRepairLP94_0 (lpPass_from_nineFast nineOuterRepairShape94 (shapeKnown 9 nineOuterRepairShape94)
    (outerFixed nineOuterRepairShape94 247 none) nineOuterRepairLP94_0 nineOuterRepairMask94 nineOuterRepairMask94OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP94_1 : ShapeLPCombo 9 := [
  (4, .score 0), (26, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (11, .score 7), (15, .score 8), (11, .union 49 22), (32, .union 97 7), (33, .union 97 69),
  (65, .union 113 21), (36, .union 134 49), (22, .union 145 70), (12, .union 145 100), (11, .union 161 7),
  (81, .union 161 23), (94, .union 161 70), (35, .union 166 81), (30, .union 176 37), (63, .union 177 135),
  (35, .union 177 150), (11, .union 193 7), (64, .union 193 38), (14, .union 193 49), (38, .union 196 49),
  (106, .union 208 134), (19, .union 209 23), (12, .union 209 84), (35, .union 224 7), (22, .union 225 71),
  (40, .union 225 145), (29, .union 262 49), (86, .union 262 81), (13, .union 263 145), (21, .union 263 193),
  (94, .union 273 97), (26, .union 273 224), (33, .union 273 261), (9, .union 289 37), (52, .union 289 38),
  (1, .union 289 54), (7, .union 289 69), (53, .union 289 145), (35, .union 289 198), (9, .union 289 208),
  (6, .union 292 97), (6, .union 292 161), (1, .union 294 177), (7, .union 304 7), (82, .union 304 193),
  (1, .union 305 39), (37, .union 305 225), (27, .union 305 261), (23, .union 321 21), (41, .union 321 71),
  (1, .union 321 86), (53, .union 321 224), (12, .union 321 276), (12, .union 324 273), (38, .union 336 133),
  (51, .union 336 145), (65, .union 337 263), (4, .union 352 37), (85, .union 352 176), (65, .union 353 209),
  (105, .union 385 22), (49, .union 385 69), (38, .union 385 164), (38, .union 388 49), (35, .union 390 321),
  (47, .union 400 37), (12, .union 400 52), (37, .union 400 71), (19, .union 400 112), (96, .union 401 7),
  (2, .union 401 209), (45, .union 416 81), (70, .union 416 112), (99, .union 417 39), (77, .union 448 133),
  (38, .union 448 148), (70, .union 449 135), (28, .union 449 261), (900, .known 511), (735, .known 510),
  (800, .known 509), (800, .known 503), (700, .fixed 501 true)]

def nineOuterRepairCase94_1 : NineOuterCase nineOuterRepairShape94 where
  d := 501
  a := none
  proof := .leaf nineOuterRepairLP94_1 (lpPass_from_nineFast nineOuterRepairShape94 (shapeKnown 9 nineOuterRepairShape94)
    (outerFixed nineOuterRepairShape94 501 none) nineOuterRepairLP94_1 nineOuterRepairMask94 nineOuterRepairMask94OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP94_2 : ShapeLPCombo 9 := [
  (26, .score 2), (15, .score 4), (15, .score 5), (15, .score 6), (15, .score 7),
  (15, .score 8), (73, .union 69 49), (11, .union 81 70), (56, .union 97 22), (11, .union 97 38),
  (13, .union 100 81), (13, .union 112 7), (63, .union 113 37), (34, .union 113 39), (115, .union 133 49),
  (33, .union 134 112), (51, .union 135 81), (11, .union 145 22), (84, .union 145 39), (55, .union 145 97),
  (50, .union 161 22), (7, .union 161 23), (42, .union 161 69), (11, .union 161 135), (3, .union 161 150),
  (13, .union 164 97), (26, .union 177 21), (71, .union 177 135), (11, .union 193 70), (13, .union 196 161),
  (20, .union 224 37), (13, .union 225 52), (41, .union 261 145), (102, .union 262 81), (14, .union 262 161),
  (91, .union 263 193), (11, .union 273 7), (55, .union 273 97), (55, .union 273 193), (69, .union 273 224),
  (13, .union 276 81), (11, .union 289 7), (23, .union 289 70), (28, .union 289 176), (31, .union 289 193),
  (97, .union 289 209), (3, .union 294 49), (89, .union 304 21), (42, .union 305 7), (27, .union 305 161),
  (28, .union 305 263), (11, .union 321 7), (32, .union 321 37), (13, .union 321 84), (84, .union 321 134),
  (24, .union 321 161), (13, .union 321 292), (13, .union 324 225), (3, .union 336 86), (27, .union 336 176),
  (3, .union 336 263), (26, .union 337 70), (71, .union 337 225), (89, .union 352 208), (41, .union 353 7),
  (13, .union 353 148), (14, .union 353 261), (126, .union 385 23), (54, .union 385 38), (11, .union 385 263),
  (13, .union 388 321), (3, .union 390 193), (89, .union 400 7), (52, .union 401 38), (16, .union 401 71),
  (29, .union 401 353), (33, .union 416 176), (56, .union 416 336), (15, .union 417 39), (79, .union 417 71),
  (3, .union 417 166), (46, .union 448 70), (43, .union 448 112), (38, .union 449 71), (60, .union 449 261),
  (900, .known 511), (795, .known 510), (800, .known 509), (800, .known 503), (696, .fixed 502 true)]

def nineOuterRepairCase94_2 : NineOuterCase nineOuterRepairShape94 where
  d := 502
  a := none
  proof := .leaf nineOuterRepairLP94_2 (lpPass_from_nineFast nineOuterRepairShape94 (shapeKnown 9 nineOuterRepairShape94)
    (outerFixed nineOuterRepairShape94 502 none) nineOuterRepairLP94_2 nineOuterRepairMask94 nineOuterRepairMask94OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP94_3 : ShapeLPCombo 9 := [
  (4, .score 0), (26, .score 2), (15, .score 4), (15, .score 5), (15, .score 6),
  (11, .score 7), (15, .score 8), (33, .union 49 37), (49, .union 97 7), (33, .union 97 69),
  (1, .union 113 54), (1, .union 113 86), (117, .union 134 81), (64, .union 145 71), (53, .union 145 112),
  (11, .union 145 135), (35, .union 150 97), (51, .union 161 23), (11, .union 161 38), (25, .union 161 69),
  (12, .union 161 100), (38, .union 161 148), (115, .union 176 70), (29, .union 177 7), (17, .union 177 39),
  (41, .union 193 38), (38, .union 193 164), (64, .union 209 133), (35, .union 209 198), (51, .union 224 133),
  (81, .union 225 135), (56, .union 261 193), (37, .union 262 49), (49, .union 262 81), (30, .union 262 224),
  (56, .union 273 37), (12, .union 273 84), (53, .union 273 161), (45, .union 273 193), (12, .union 276 145),
  (20, .union 289 22), (52, .union 289 39), (8, .union 289 208), (17, .union 289 225), (33, .union 289 261),
  (3, .union 292 145), (1, .union 294 49), (15, .union 304 22), (1, .union 304 70), (28, .union 304 208),
  (31, .union 305 39), (35, .union 305 263), (34, .union 321 38), (94, .union 321 49), (12, .union 324 193),
  (1, .union 326 161), (80, .union 336 22), (12, .union 337 21), (53, .union 337 177), (48, .union 352 145),
  (9, .union 352 292), (65, .union 353 263), (76, .union 385 21), (12, .union 385 52), (31, .union 385 69),
  (38, .union 385 196), (35, .union 385 224), (38, .union 388 321), (35, .union 390 289), (47, .union 400 97),
  (36, .union 400 112), (32, .union 400 352), (49, .union 401 23), (25, .union 401 134), (16, .union 401 135),
  (8, .union 401 336), (36, .union 416 71), (78, .union 416 208), (1, .union 417 97), (63, .union 417 113),
  (35, .union 417 166), (115, .union 448 7), (30, .union 449 38), (24, .union 449 135), (45, .union 449 304),
  (900, .known 511), (735, .known 510), (800, .known 509), (800, .known 503), (313, .fixed 505 true)]

def nineOuterRepairCase94_3 : NineOuterCase nineOuterRepairShape94 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP94_3 (lpPass_from_nineFast nineOuterRepairShape94 (shapeKnown 9 nineOuterRepairShape94)
    (outerFixed nineOuterRepairShape94 505 none) nineOuterRepairLP94_3 nineOuterRepairMask94 nineOuterRepairMask94OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP94_4 : ShapeLPCombo 9 := [
  (26, .score 2), (15, .score 4), (15, .score 5), (15, .score 6), (15, .score 7),
  (15, .score 8), (11, .union 81 22), (13, .union 81 37), (13, .union 84 49), (8, .union 112 38),
  (97, .union 113 23), (117, .union 134 49), (8, .union 135 81), (11, .union 145 23), (55, .union 145 97),
  (3, .union 150 81), (1, .union 161 22), (86, .union 161 70), (11, .union 161 135), (13, .union 161 148),
  (13, .union 164 81), (49, .union 177 22), (48, .union 177 39), (11, .union 193 7), (102, .union 193 37),
  (77, .union 193 38), (9, .union 196 49), (3, .union 208 7), (50, .union 224 69), (52, .union 225 135),
  (48, .union 261 97), (42, .union 261 112), (25, .union 261 161), (117, .union 262 81), (49, .union 263 97),
  (11, .union 273 7), (23, .union 273 97), (115, .union 273 133), (1, .union 273 135), (3, .union 273 166),
  (39, .union 273 224), (13, .union 276 81), (25, .union 289 23), (65, .union 289 69), (62, .union 289 135),
  (32, .union 289 209), (13, .union 292 81), (3, .union 294 49), (86, .union 304 208), (65, .union 305 209),
  (19, .union 321 21), (1, .union 321 22), (11, .union 321 70), (55, .union 321 145), (55, .union 321 161),
  (4, .union 321 196), (32, .union 321 305), (89, .union 336 176), (95, .union 337 71), (3, .union 337 86),
  (32, .union 352 38), (57, .union 352 145), (85, .union 353 39), (12, .union 353 145), (11, .union 385 7),
  (59, .union 385 21), (48, .union 385 49), (20, .union 385 70), (39, .union 385 71), (13, .union 385 324),
  (13, .union 388 321), (3, .union 390 304), (56, .union 400 22), (30, .union 401 7), (16, .union 401 97),
  (46, .union 401 225), (7, .union 401 289), (56, .union 416 7), (33, .union 416 400), (97, .union 417 7),
  (36, .union 448 21), (13, .union 448 52), (40, .union 448 112), (13, .union 449 100), (84, .union 449 263),
  (900, .known 511), (795, .known 510), (800, .known 509), (800, .known 503), (696, .fixed 508 true)]

def nineOuterRepairCase94_4 : NineOuterCase nineOuterRepairShape94 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP94_4 (lpPass_from_nineFast nineOuterRepairShape94 (shapeKnown 9 nineOuterRepairShape94)
    (outerFixed nineOuterRepairShape94 508 none) nineOuterRepairLP94_4 nineOuterRepairMask94 nineOuterRepairMask94OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
