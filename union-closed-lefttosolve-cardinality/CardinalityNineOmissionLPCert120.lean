import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape120 : OmissionShape := [(1,0), (1,1), (1,3), (2,0)]

private def lpAssume120_1 : List (ℕ × Bool) := []
private def lpCombo120_1 : ShapeLPCombo := [
  (19, .unit 0),
  (12, .union 7 400),
  (11, .union 7 432),
  (7, .union 7 480),
  (9, .union 21 416),
  (8, .union 22 97),
  (12, .union 22 448),
  (3, .union 22 505),
  (8, .union 23 49),
  (1, .union 23 417),
  (9, .union 37 385),
  (1, .union 38 112),
  (6, .union 38 120),
  (15, .union 38 505),
  (9, .union 39 385),
  (3, .union 49 70),
  (2, .union 49 120),
  (10, .union 49 449),
  (2, .union 52 416),
  (9, .union 69 120),
  (7, .union 70 385),
  (8, .union 70 400),
  (5, .union 70 464),
  (4, .union 71 97),
  (4, .union 71 416),
  (8, .union 81 385),
  (15, .union 81 416),
  (2, .union 84 385),
  (1, .union 97 416),
  (10, .union 97 448),
  (2, .union 100 385),
  (1, .union 112 385),
  (5, .union 112 390),
  (9, .union 112 448),
  (6, .union 388 401),
  (2, .union 388 417),
  (9, .union 388 449),
  (2, .union 389 417),
  (11, .union 390 400),
  (4, .union 390 417),
  (11, .union 401 417),
  (3, .union 401 464),
  (3, .union 464 480),
  (2, .score 0),
  (5, .score 2),
  (3, .score 4),
  (3, .score 5),
  (3, .score 6),
  (4, .score 7),
  (156, .known 511),
  (121, .known 510),
  (155, .known 509),
  (155, .known 503),
  (27, .rank 6),
  (80, .rank 7)
]
private def lpNode120_1 : ShapeUnsat lpShape120 1 lpAssume120_1 := .leaf lpCombo120_1 (by decide +kernel)

def lpProof120 : ShapeUnsat lpShape120 1 [] := lpNode120_1

end UnionClosedBoundary.NineMask
