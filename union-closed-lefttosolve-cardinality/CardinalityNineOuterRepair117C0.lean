import CardinalityNineOuterRepair117Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP117_0 : ShapeLPCombo 9 := [
  (4, .score 0), (11, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (11, .union 35 14), (35, .union 67 41), (11, .union 76 67),
  (63, .union 77 35), (54, .union 97 11), (54, .union 97 14), (24, .union 98 13), (39, .union 98 42),
  (34, .union 99 73), (3, .union 131 97), (52, .union 131 98), (87, .union 137 35), (39, .union 138 67),
  (55, .union 161 44), (34, .union 161 76), (1, .union 162 15), (41, .union 162 44), (98, .union 163 15),
  (73, .union 193 45), (34, .union 193 142), (34, .union 195 78), (11, .union 200 67), (11, .union 224 104),
  (39, .union 259 74), (35, .union 259 77), (53, .union 259 97), (48, .union 259 140), (18, .union 259 224),
  (18, .union 265 35), (41, .union 266 131), (90, .union 268 67), (11, .union 269 131), (26, .union 269 161),
  (34, .union 289 41), (25, .union 289 45), (67, .union 289 140), (39, .union 289 193), (18, .union 290 193),
  (99, .union 290 194), (36, .union 291 46), (64, .union 291 269), (53, .union 321 13), (68, .union 321 14),
  (32, .union 321 131), (13, .union 321 296), (40, .union 322 161), (73, .union 322 162), (20, .union 323 15),
  (16, .union 323 194), (62, .union 323 225), (2, .union 323 300), (9, .union 328 161), (4, .union 328 322),
  (19, .union 352 44), (70, .union 352 76), (64, .union 353 195), (2, .union 354 78), (26, .union 385 13),
  (16, .union 385 15), (58, .union 385 224), (27, .union 385 268), (38, .union 385 270), (53, .union 386 73),
  (64, .union 386 99), (98, .union 387 141), (13, .union 392 35), (2, .union 396 387), (18, .union 416 41),
  (71, .union 416 265), (11, .union 417 14), (53, .union 417 131), (2, .union 418 142), (89, .union 448 13),
  (59, .union 449 11), (4, .union 449 67), (2, .union 450 11), (900, .known 511), (732, .known 510),
  (615, .known 509), (800, .known 507), (800, .known 495), (480, .fixed 239 true)]

def nineOuterRepairCase117_0 : NineOuterCase nineOuterRepairShape117 where
  d := 239
  a := none
  proof := .leaf nineOuterRepairLP117_0 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 239 none) nineOuterRepairLP117_0 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP117_1 : ShapeLPCombo 9 := [
  (7, .score 0), (8, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (11, .union 35 15), (116, .union 67 44), (58, .union 76 35),
  (11, .union 76 67), (11, .union 131 15), (64, .union 131 41), (35, .union 131 45), (14, .union 131 46),
  (19, .union 131 74), (57, .union 137 35), (91, .union 161 13), (53, .union 162 97), (58, .union 162 140),
  (99, .union 163 15), (12, .union 168 35), (79, .union 193 14), (115, .union 194 11), (25, .union 194 74),
  (1, .union 195 108), (67, .union 195 142), (12, .union 200 161), (21, .union 225 141), (29, .union 226 46),
  (7, .union 259 137), (47, .union 259 141), (89, .union 259 224), (12, .union 259 225), (11, .union 265 67),
  (34, .union 266 98), (9, .union 266 131), (23, .union 268 97), (31, .union 270 195), (11, .union 270 259),
  (87, .union 289 14), (53, .union 289 67), (47, .union 290 76), (63, .union 290 138), (30, .union 290 193),
  (53, .union 291 265), (46, .union 291 269), (63, .union 321 42), (12, .union 321 104), (27, .union 321 131),
  (39, .union 321 140), (6, .union 322 74), (29, .union 322 162), (93, .union 322 268), (12, .union 322 296),
  (12, .union 323 15), (49, .union 323 77), (35, .union 323 78), (3, .union 323 226), (20, .union 352 140),
  (38, .union 352 161), (32, .union 352 193), (33, .union 353 45), (53, .union 385 35), (23, .union 385 46),
  (64, .union 385 97), (106, .union 386 98), (22, .union 386 269), (12, .union 386 328), (99, .union 387 99),
  (12, .union 392 259), (77, .union 416 13), (12, .union 416 270), (32, .union 417 354), (1, .union 417 396),
  (20, .union 418 266), (12, .union 418 270), (64, .union 448 73), (13, .union 448 74), (12, .union 448 131),
  (19, .union 449 77), (14, .union 449 259), (32, .union 450 78), (900, .known 511), (674, .known 510),
  (672, .known 509), (800, .known 507), (800, .known 495), (700, .fixed 491 true)]

def nineOuterRepairCase117_1 : NineOuterCase nineOuterRepairShape117 where
  d := 491
  a := none
  proof := .leaf nineOuterRepairLP117_1 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 491 none) nineOuterRepairLP117_1 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP117_2 : ShapeLPCombo 9 := [
  (11, .score 0), (4, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (45, .union 67 42), (115, .union 67 44), (8, .union 77 35),
  (16, .union 99 41), (21, .union 131 41), (46, .union 131 97), (12, .union 137 97), (89, .union 138 35),
  (11, .union 142 131), (51, .union 161 76), (60, .union 162 11), (51, .union 162 14), (33, .union 163 46),
  (26, .union 193 15), (6, .union 194 35), (25, .union 194 77), (52, .union 194 142), (64, .union 195 15),
  (33, .union 195 45), (3, .union 195 137), (45, .union 224 140), (67, .union 226 46), (11, .union 259 13),
  (44, .union 259 42), (45, .union 259 97), (11, .union 259 104), (70, .union 259 140), (11, .union 259 224),
  (27, .union 265 99), (75, .union 266 35), (14, .union 266 194), (49, .union 268 98), (66, .union 268 131),
  (33, .union 270 67), (54, .union 289 11), (130, .union 290 13), (37, .union 290 131), (60, .union 291 74),
  (33, .union 291 269), (11, .union 296 131), (38, .union 321 14), (25, .union 321 161), (52, .union 321 194),
  (52, .union 322 14), (43, .union 322 15), (37, .union 322 73), (28, .union 322 161), (6, .union 322 291),
  (100, .union 323 78), (11, .union 328 161), (28, .union 352 74), (27, .union 352 162), (33, .union 352 224),
  (67, .union 354 270), (15, .union 385 35), (100, .union 385 98), (52, .union 386 14), (64, .union 386 76),
  (18, .union 386 98), (22, .union 386 137), (11, .union 386 168), (57, .union 387 99), (33, .union 387 141),
  (10, .union 387 265), (11, .union 392 97), (89, .union 416 193), (37, .union 418 142), (19, .union 418 194),
  (11, .union 418 200), (29, .union 448 162), (60, .union 448 289), (67, .union 450 163), (900, .known 511),
  (611, .known 510), (737, .known 509), (800, .known 507), (800, .known 495), (645, .fixed 493 true)]

def nineOuterRepairCase117_2 : NineOuterCase nineOuterRepairShape117 where
  d := 493
  a := none
  proof := .leaf nineOuterRepairLP117_2 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 493 none) nineOuterRepairLP117_2 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP117_3 : ShapeLPCombo 9 := [
  (7, .score 0), (8, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (11, .union 35 13), (11, .union 67 14), (29, .union 73 35),
  (47, .union 97 13), (35, .union 98 15), (6, .union 98 45), (25, .union 99 45), (12, .union 104 99),
  (5, .union 131 41), (102, .union 131 44), (59, .union 138 35), (62, .union 141 67), (11, .union 142 131),
  (112, .union 161 14), (31, .union 161 67), (22, .union 162 97), (85, .union 193 13), (60, .union 193 137),
  (13, .union 194 73), (36, .union 195 11), (36, .union 195 142), (12, .union 200 35), (14, .union 224 142),
  (39, .union 225 77), (27, .union 226 46), (11, .union 259 13), (63, .union 259 41), (53, .union 259 97),
  (11, .union 259 141), (53, .union 259 194), (68, .union 265 35), (42, .union 266 98), (87, .union 268 67),
  (73, .union 269 131), (23, .union 270 162), (39, .union 289 14), (1, .union 289 108), (16, .union 289 224),
  (35, .union 290 78), (32, .union 290 140), (69, .union 290 194), (99, .union 291 15), (23, .union 321 73),
  (56, .union 321 76), (37, .union 321 162), (29, .union 321 268), (52, .union 322 11), (84, .union 322 140),
  (60, .union 323 163), (39, .union 323 270), (59, .union 352 74), (30, .union 352 76), (4, .union 353 45),
  (35, .union 353 77), (27, .union 354 78), (22, .union 385 97), (40, .union 385 98), (53, .union 385 162),
  (12, .union 385 168), (17, .union 385 266), (18, .union 386 13), (13, .union 386 44), (13, .union 386 98),
  (8, .union 386 137), (59, .union 386 224), (12, .union 386 296), (12, .union 386 328), (35, .union 387 46),
  (2, .union 387 73), (62, .union 387 99), (12, .union 392 35), (1, .union 396 161), (59, .union 416 42),
  (30, .union 416 76), (39, .union 417 45), (27, .union 418 195), (89, .union 448 289), (39, .union 449 163),
  (27, .union 450 11), (900, .known 511), (684, .known 510), (662, .known 509), (800, .known 507),
  (800, .known 495), (313, .fixed 499 true)]

def nineOuterRepairCase117_3 : NineOuterCase nineOuterRepairShape117 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP117_3 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 499 none) nineOuterRepairLP117_3 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP117_4 : ShapeLPCombo 9 := [
  (11, .score 0), (4, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (11, .union 35 13), (11, .union 67 15), (115, .union 67 44),
  (31, .union 76 35), (22, .union 97 73), (41, .union 98 14), (33, .union 98 42), (70, .union 99 46),
  (11, .union 131 14), (55, .union 131 42), (52, .union 131 98), (11, .union 131 104), (23, .union 137 67),
  (66, .union 138 35), (23, .union 138 67), (5, .union 162 11), (41, .union 162 13), (37, .union 162 41),
  (32, .union 162 76), (33, .union 163 45), (11, .union 168 131), (52, .union 194 14), (22, .union 194 74),
  (15, .union 194 77), (22, .union 195 15), (11, .union 195 73), (33, .union 195 141), (33, .union 195 142),
  (11, .union 200 194), (4, .union 224 73), (30, .union 226 46), (115, .union 259 140), (52, .union 259 162),
  (26, .union 259 193), (56, .union 266 35), (30, .union 268 35), (33, .union 268 97), (59, .union 289 193),
  (56, .union 289 194), (67, .union 290 74), (30, .union 290 78), (49, .union 290 97), (21, .union 290 193),
  (100, .union 291 15), (89, .union 321 13), (26, .union 321 161), (52, .union 322 76), (18, .union 322 77),
  (3, .union 322 163), (52, .union 322 224), (33, .union 322 266), (9, .union 322 296), (64, .union 323 163),
  (36, .union 323 226), (11, .union 328 194), (3, .union 352 67), (52, .union 352 131), (33, .union 352 224),
  (67, .union 354 78), (64, .union 385 11), (14, .union 385 137), (37, .union 385 265), (46, .union 386 11),
  (17, .union 386 67), (41, .union 386 98), (8, .union 386 193), (52, .union 386 268), (2, .union 386 296),
  (31, .union 387 99), (33, .union 387 269), (36, .union 387 270), (11, .union 392 97), (89, .union 416 14),
  (67, .union 418 142), (89, .union 448 161), (3, .union 450 78), (64, .union 450 270), (900, .known 511),
  (611, .known 510), (737, .known 509), (800, .known 507), (800, .known 495), (645, .fixed 505 true)]

def nineOuterRepairCase117_4 : NineOuterCase nineOuterRepairShape117 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP117_4 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 505 none) nineOuterRepairLP117_4 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP117_5 : ShapeLPCombo 9 := [
  (5, .score 0), (9, .score 1), (26, .score 3), (15, .score 5), (15, .score 6),
  (15, .score 7), (15, .score 8), (9, .union 67 15), (113, .union 67 44), (47, .union 97 41),
  (68, .union 97 76), (25, .union 98 11), (47, .union 98 76), (49, .union 98 78), (100, .union 99 15),
  (9, .union 131 13), (97, .union 140 35), (19, .union 141 67), (42, .union 161 14), (27, .union 161 15),
  (34, .union 161 137), (14, .union 162 77), (19, .union 162 140), (53, .union 163 67), (47, .union 163 142),
  (11, .union 168 35), (68, .union 193 141), (23, .union 194 42), (20, .union 194 137), (4, .union 259 98),
  (49, .union 259 138), (53, .union 259 161), (87, .union 259 224), (79, .union 265 131), (49, .union 266 35),
  (23, .union 268 195), (72, .union 269 131), (111, .union 289 14), (32, .union 289 41), (87, .union 290 193),
  (23, .union 290 194), (15, .union 290 269), (87, .union 291 45), (36, .union 321 35), (25, .union 321 137),
  (14, .union 321 195), (68, .union 321 268), (11, .union 321 296), (9, .union 322 13), (11, .union 322 104),
  (93, .union 322 162), (12, .union 322 289), (67, .union 323 77), (33, .union 323 131), (11, .union 328 194),
  (41, .union 352 194), (24, .union 352 268), (51, .union 353 195), (3, .union 354 194), (4, .union 385 11),
  (68, .union 385 13), (26, .union 385 42), (6, .union 385 77), (1, .union 385 142), (5, .union 385 194),
  (11, .union 385 200), (23, .union 385 352), (10, .union 385 354), (46, .union 386 13), (79, .union 386 73),
  (36, .union 387 46), (3, .union 387 225), (13, .union 387 226), (49, .union 387 270), (11, .union 392 195),
  (50, .union 416 13), (38, .union 416 97), (49, .union 417 74), (2, .union 417 97), (13, .union 418 46),
  (87, .union 448 11), (2, .union 449 44), (49, .union 449 225), (13, .union 450 291), (900, .known 511),
  (712, .known 510), (639, .known 509), (800, .known 507), (800, .known 495), (480, .fixed 508 true)]

def nineOuterRepairCase117_5 : NineOuterCase nineOuterRepairShape117 where
  d := 508
  a := none
  proof := .leaf nineOuterRepairLP117_5 (lpPass_from_nineFast nineOuterRepairShape117 (shapeKnown 9 nineOuterRepairShape117)
    (outerFixed nineOuterRepairShape117 508 none) nineOuterRepairLP117_5 nineOuterRepairMask117 nineOuterRepairMask117OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
