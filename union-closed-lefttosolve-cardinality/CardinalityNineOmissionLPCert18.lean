import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape18 : OmissionShape := [(1,0), (1,0), (1,0), (2,4)]

private def lpAssume18_1 : List (ℕ × Bool) := []
private def lpCombo18_1 : ShapeLPCombo := [
  (18, .unit 0),
  (1, .union 7 162),
  (1, .union 7 321),
  (9, .union 7 352),
  (9, .union 7 416),
  (9, .union 7 448),
  (2, .union 35 196),
  (2, .union 35 261),
  (13, .union 35 321),
  (7, .union 35 385),
  (2, .union 37 70),
  (1, .union 37 134),
  (2, .union 37 321),
  (12, .union 37 322),
  (7, .union 37 388),
  (6, .union 38 194),
  (3, .union 38 324),
  (13, .union 38 386),
  (9, .union 39 388),
  (1, .union 67 134),
  (16, .union 67 164),
  (6, .union 67 385),
  (1, .union 69 131),
  (16, .union 69 290),
  (3, .union 69 292),
  (3, .union 69 385),
  (1, .union 70 161),
  (7, .union 70 162),
  (1, .union 70 261),
  (10, .union 70 292),
  (3, .union 70 386),
  (9, .union 71 161),
  (13, .union 97 133),
  (3, .union 97 134),
  (13, .union 98 131),
  (3, .union 98 261),
  (8, .union 100 135),
  (8, .union 100 261),
  (1, .union 131 263),
  (3, .union 131 292),
  (4, .union 131 322),
  (10, .union 133 324),
  (16, .union 134 289),
  (3, .union 134 324),
  (1, .union 135 263),
  (6, .union 161 261),
  (6, .union 162 259),
  (2, .union 162 263),
  (16, .union 193 262),
  (2, .union 194 259),
  (7, .union 194 262),
  (15, .union 196 259),
  (4, .union 224 261),
  (5, .union 224 263),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (3, .score 5),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (165, .known 511),
  (112, .known 510),
  (112, .known 509),
  (112, .known 507),
  (22, .rank 5),
  (31, .rank 6),
  (67, .rank 7)
]
private def lpNode18_1 : ShapeUnsat lpShape18 1 lpAssume18_1 := .leaf lpCombo18_1 (by decide +kernel)

def lpProof18 : ShapeUnsat lpShape18 1 [] := lpNode18_1

end UnionClosedBoundary.NineMask
