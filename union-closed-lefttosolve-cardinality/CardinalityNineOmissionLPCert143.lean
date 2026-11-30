import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape143 : OmissionShape := [(1,0), (1,3), (2,0), (2,0)]

private def lpAssume143_1 : List (ℕ × Bool) := []
private def lpCombo143_1 : ShapeLPCombo := [
  (23, .unit 0),
  (9, .union 13 97),
  (16, .union 13 385),
  (9, .union 21 97),
  (16, .union 21 385),
  (19, .union 25 97),
  (6, .union 25 481),
  (1, .union 28 97),
  (11, .union 28 385),
  (3, .union 30 104),
  (8, .union 30 112),
  (2, .union 97 116),
  (3, .union 97 396),
  (3, .union 97 408),
  (22, .union 100 400),
  (10, .union 100 480),
  (11, .union 101 105),
  (6, .union 101 112),
  (3, .union 101 113),
  (26, .union 104 388),
  (3, .union 104 480),
  (1, .union 105 113),
  (9, .union 105 389),
  (3, .union 108 481),
  (18, .union 112 392),
  (6, .union 113 388),
  (7, .union 113 389),
  (3, .union 113 392),
  (1, .union 116 481),
  (3, .union 120 481),
  (3, .union 385 404),
  (4, .union 389 392),
  (7, .union 392 480),
  (20, .union 393 401),
  (10, .union 400 480),
  (2, .score 0),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (5, .score 5),
  (5, .score 7),
  (208, .known 511),
  (153, .known 510),
  (185, .known 509),
  (38, .rank 6),
  (90, .rank 7)
]
private def lpNode143_1 : ShapeUnsat lpShape143 1 lpAssume143_1 := .leaf lpCombo143_1 (by decide +kernel)

def lpProof143 : ShapeUnsat lpShape143 1 [] := lpNode143_1

end UnionClosedBoundary.NineMask
