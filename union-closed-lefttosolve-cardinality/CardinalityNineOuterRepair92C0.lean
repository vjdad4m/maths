import CardinalityNineOuterRepair92Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP92_0 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (17, .score 5), (17, .score 6),
  (17, .score 7), (17, .score 8), (100, .union 69 38), (33, .union 71 39), (76, .union 131 70),
  (4, .union 131 98), (7, .union 133 35), (28, .union 133 38), (15, .union 133 100), (50, .union 134 37),
  (50, .union 161 97), (41, .union 164 100), (48, .union 164 131), (78, .union 193 37), (46, .union 194 7),
  (11, .union 196 67), (19, .union 196 162), (2, .union 224 35), (9, .union 224 196), (17, .union 259 39),
  (24, .union 259 98), (44, .union 259 133), (43, .union 259 194), (39, .union 261 224), (117, .union 262 67),
  (11, .union 262 193), (17, .union 263 71), (33, .union 263 162), (78, .union 289 134), (56, .union 290 7),
  (33, .union 290 133), (28, .union 292 69), (61, .union 292 98), (39, .union 321 97), (89, .union 322 35),
  (50, .union 324 135), (39, .union 324 161), (15, .union 352 7), (24, .union 352 100), (11, .union 352 289),
  (30, .union 385 35), (9, .union 385 100), (50, .union 385 321), (89, .union 386 261), (52, .union 388 70),
  (37, .union 388 162), (50, .union 416 7), (50, .union 448 196), (900, .known 511), (611, .known 510),
  (611, .known 509), (611, .known 507), (700, .fixed 487 true)]

def nineOuterRepairCase92_0 : NineOuterCase nineOuterRepairShape92 where
  d := 487
  a := none
  proof := .leaf nineOuterRepairLP92_0 (lpPass_from_nineFast nineOuterRepairShape92 (shapeKnown 9 nineOuterRepairShape92)
    (outerFixed nineOuterRepairShape92 487 none) nineOuterRepairLP92_0 nineOuterRepairMask92 nineOuterRepairMask92OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP92_1 : ShapeLPCombo 9 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (17, .score 5), (17, .score 6),
  (17, .score 7), (17, .score 8), (128, .union 67 38), (2, .union 97 7), (4, .union 100 7),
  (39, .union 131 69), (87, .union 133 97), (28, .union 134 35), (26, .union 135 35), (39, .union 161 69),
  (58, .union 162 7), (8, .union 164 7), (81, .union 164 98), (68, .union 193 37), (89, .union 194 7),
  (6, .union 196 7), (11, .union 224 193), (59, .union 259 37), (68, .union 259 134), (74, .union 261 35),
  (24, .union 261 135), (29, .union 261 196), (2, .union 262 71), (85, .union 262 100), (41, .union 262 133),
  (8, .union 289 98), (50, .union 289 161), (31, .union 289 162), (89, .union 290 131), (81, .union 321 70),
  (89, .union 322 292), (29, .union 324 134), (50, .union 324 263), (50, .union 385 39), (21, .union 385 196),
  (8, .union 385 321), (10, .union 385 324), (47, .union 386 70), (9, .union 386 193), (33, .union 386 196),
  (39, .union 388 224), (50, .union 388 352), (48, .union 416 71), (2, .union 416 134), (50, .union 448 69),
  (900, .known 511), (611, .known 510), (611, .known 509), (611, .known 507), (367, .fixed 505 true)]

def nineOuterRepairCase92_1 : NineOuterCase nineOuterRepairShape92 where
  d := 505
  a := none
  proof := .leaf nineOuterRepairLP92_1 (lpPass_from_nineFast nineOuterRepairShape92 (shapeKnown 9 nineOuterRepairShape92)
    (outerFixed nineOuterRepairShape92 505 none) nineOuterRepairLP92_1 nineOuterRepairMask92 nineOuterRepairMask92OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
