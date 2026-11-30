import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape176 : OmissionShape := [(1,3), (1,4)]

private def lpAssume176_1 : List (ℕ × Bool) := []
private def lpCombo176_1 : ShapeLPCombo := [
  (19, .unit 0),
  (1, .union 14 98),
  (2, .union 14 100),
  (15, .union 14 392),
  (3, .union 15 70),
  (3, .union 15 134),
  (3, .union 15 194),
  (3, .union 15 268),
  (3, .union 15 322),
  (3, .union 15 392),
  (4, .union 15 448),
  (1, .union 38 262),
  (19, .union 38 416),
  (2, .union 42 44),
  (2, .union 42 168),
  (15, .union 42 194),
  (2, .union 42 290),
  (2, .union 44 168),
  (11, .union 44 196),
  (6, .union 44 224),
  (1, .union 70 138),
  (11, .union 70 164),
  (4, .union 70 262),
  (18, .union 74 296),
  (1, .union 76 200),
  (7, .union 76 266),
  (10, .union 76 290),
  (12, .union 98 266),
  (5, .union 98 292),
  (2, .union 98 324),
  (15, .union 100 138),
  (1, .union 100 200),
  (2, .union 100 268),
  (2, .union 104 196),
  (18, .union 104 386),
  (7, .union 134 290),
  (9, .union 134 352),
  (2, .union 138 448),
  (4, .union 140 268),
  (2, .union 140 296),
  (13, .union 140 448),
  (16, .union 162 200),
  (4, .union 162 388),
  (9, .union 164 322),
  (16, .union 168 324),
  (1, .union 194 290),
  (6, .union 196 268),
  (14, .union 224 292),
  (4, .union 262 268),
  (9, .union 262 352),
  (1, .union 292 416),
  (4, .union 322 328),
  (2, .union 322 352),
  (14, .union 328 388),
  (3, .score 1),
  (3, .score 2),
  (3, .score 3),
  (3, .score 5),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (172, .known 511),
  (153, .known 510),
  (153, .known 495),
  (4, .rank 5),
  (43, .rank 6),
  (92, .rank 7)
]
private def lpNode176_1 : ShapeUnsat lpShape176 1 lpAssume176_1 := .leaf lpCombo176_1 (by decide +kernel)

def lpProof176 : ShapeUnsat lpShape176 1 [] := lpNode176_1

end UnionClosedBoundary.NineMask
