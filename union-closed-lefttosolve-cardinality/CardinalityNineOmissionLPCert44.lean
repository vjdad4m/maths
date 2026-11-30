import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape44 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,3)]

private def lpAssume44_1 : List (ℕ × Bool) := []
private def lpCombo44_1 : ShapeLPCombo := [
  (17, .unit 0),
  (2, .union 7 138),
  (3, .union 7 269),
  (3, .union 7 270),
  (9, .union 7 328),
  (8, .union 7 386),
  (3, .union 7 448),
  (9, .union 11 69),
  (2, .union 11 140),
  (5, .union 11 194),
  (3, .union 11 263),
  (7, .union 11 324),
  (8, .union 13 74),
  (2, .union 13 139),
  (9, .union 13 321),
  (2, .union 13 386),
  (6, .union 13 392),
  (8, .union 14 131),
  (7, .union 14 265),
  (11, .union 14 388),
  (6, .union 15 193),
  (9, .union 15 322),
  (2, .union 67 142),
  (5, .union 67 265),
  (11, .union 67 385),
  (2, .union 69 134),
  (7, .union 69 141),
  (19, .union 70 140),
  (4, .union 71 134),
  (3, .union 73 142),
  (16, .union 73 261),
  (6, .union 74 137),
  (4, .union 74 139),
  (4, .union 75 138),
  (6, .union 76 133),
  (8, .union 76 138),
  (2, .union 76 261),
  (3, .union 76 267),
  (4, .union 77 262),
  (4, .union 78 259),
  (13, .union 131 196),
  (10, .union 133 262),
  (5, .union 133 268),
  (11, .union 134 259),
  (3, .union 134 262),
  (7, .union 135 194),
  (14, .union 137 266),
  (6, .union 138 193),
  (2, .union 139 324),
  (3, .union 142 266),
  (13, .union 200 268),
  (2, .union 259 386),
  (5, .union 265 392),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (2, .score 3),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (150, .known 511),
  (101, .known 510),
  (101, .known 509),
  (101, .known 507),
  (101, .known 503),
  (26, .rank 6),
  (60, .rank 7)
]
private def lpNode44_1 : ShapeUnsat lpShape44 1 lpAssume44_1 := .leaf lpCombo44_1 (by decide +kernel)

def lpProof44 : ShapeUnsat lpShape44 1 [] := lpNode44_1

end UnionClosedBoundary.NineMask
