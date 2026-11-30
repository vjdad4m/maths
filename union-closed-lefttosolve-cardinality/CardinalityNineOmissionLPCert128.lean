import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape128 : OmissionShape := [(1,0), (1,1), (2,4)]

private def lpAssume128_1 : List (ℕ × Bool) := []
private def lpCombo128_1 : ShapeLPCombo := [
  (26, .unit 0),
  (9, .union 7 352),
  (20, .union 7 448),
  (1, .union 7 505),
  (3, .union 37 385),
  (2, .union 38 193),
  (27, .union 38 505),
  (3, .union 69 385),
  (1, .union 70 224),
  (13, .union 70 416),
  (16, .union 70 505),
  (23, .union 97 262),
  (1, .union 100 161),
  (2, .union 100 385),
  (3, .union 133 321),
  (23, .union 134 289),
  (6, .union 134 352),
  (8, .union 161 193),
  (3, .union 161 261),
  (8, .union 161 385),
  (3, .union 161 448),
  (3, .union 164 193),
  (8, .union 193 321),
  (3, .union 193 324),
  (3, .union 196 385),
  (6, .union 224 262),
  (3, .union 224 292),
  (5, .union 224 385),
  (9, .union 224 416),
  (8, .union 321 352),
  (3, .union 321 388),
  (2, .union 321 416),
  (4, .score 0),
  (7, .score 2),
  (4, .score 5),
  (4, .score 6),
  (4, .score 7),
  (4, .score 8),
  (188, .known 511),
  (142, .known 510),
  (206, .known 509),
  (45, .rank 5),
  (18, .rank 6),
  (124, .rank 7)
]
private def lpNode128_1 : ShapeUnsat lpShape128 1 lpAssume128_1 := .leaf lpCombo128_1 (by decide +kernel)

def lpProof128 : ShapeUnsat lpShape128 1 [] := lpNode128_1

end UnionClosedBoundary.NineMask
