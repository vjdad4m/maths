import CardinalityNineOuterRepair113Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 65000
set_option maxHeartbeats 22000000

private def nineOuterRepairLP113_0 : ShapeLPCombo 9 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (13, .score 3), (16, .score 6),
  (16, .score 7), (16, .score 8), (900, .known 511), (573, .known 510), (573, .known 509),
  (573, .known 507), (573, .known 503), (700, .fixed 463 true)]

def nineOuterRepairCase113_0 : NineOuterCase nineOuterRepairShape113 where
  d := 463
  a := none
  proof := .leaf nineOuterRepairLP113_0 (lpPass_from_nineFast nineOuterRepairShape113 (shapeKnown 9 nineOuterRepairShape113)
    (outerFixed nineOuterRepairShape113 463 none) nineOuterRepairLP113_0 nineOuterRepairMask113 nineOuterRepairMask113OK (by decide +kernel) (by decide +kernel))

private def nineOuterRepairLP113_1 : ShapeLPCombo 9 := [
  (13, .score 0), (14, .score 1), (8, .score 2), (11, .score 3), (18, .score 6),
  (18, .score 7), (18, .score 8), (25, .union 67 13), (75, .union 69 11), (6, .union 131 67),
  (24, .union 134 70), (96, .union 134 73), (24, .union 135 14), (4, .union 135 70), (67, .union 137 14),
  (51, .union 138 74), (40, .union 138 78), (9, .union 140 15), (48, .union 140 70), (58, .union 193 67),
  (11, .union 194 73), (38, .union 194 142), (43, .union 196 13), (68, .union 200 13), (42, .union 259 13),
  (47, .union 259 15), (45, .union 261 70), (83, .union 261 131), (1, .union 261 140), (87, .union 262 76),
  (33, .union 262 140), (11, .union 263 11), (15, .union 263 141), (2, .union 263 142), (54, .union 265 69),
  (7, .union 265 137), (46, .union 265 196), (20, .union 266 74), (48, .union 266 140), (28, .union 268 74),
  (86, .union 268 133), (51, .union 269 76), (37, .union 270 77), (58, .union 321 7), (27, .union 322 71),
  (14, .union 322 77), (8, .union 322 138), (53, .union 324 11), (36, .union 324 141), (37, .union 328 7),
  (31, .union 328 266), (51, .union 385 7), (7, .union 385 268), (14, .union 386 7), (6, .union 386 14),
  (30, .union 386 133), (73, .union 388 14), (13, .union 388 133), (3, .union 388 270), (35, .union 392 15),
  (33, .union 392 137), (18, .union 448 268), (900, .known 511), (587, .known 510), (566, .known 509),
  (663, .known 507), (611, .known 503), (412, .fixed 499 true)]

def nineOuterRepairCase113_1 : NineOuterCase nineOuterRepairShape113 where
  d := 499
  a := none
  proof := .leaf nineOuterRepairLP113_1 (lpPass_from_nineFast nineOuterRepairShape113 (shapeKnown 9 nineOuterRepairShape113)
    (outerFixed nineOuterRepairShape113 499 none) nineOuterRepairLP113_1 nineOuterRepairMask113 nineOuterRepairMask113OK (by decide +kernel) (by decide +kernel))

end UnionClosedBoundary.FiniteMask
