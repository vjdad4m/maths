import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape51 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (2,0), (2,0)]

private def lpAssume51_1 : List (ℕ × Bool) := []
private def lpCombo51_1 : ShapeLPCombo := [
  (17, .unit 0),
  (1, .union 7 22),
  (4, .union 7 26),
  (1, .union 7 97),
  (1, .union 7 99),
  (16, .union 7 112),
  (3, .union 7 120),
  (2, .union 7 386),
  (14, .union 19 388),
  (3, .union 21 97),
  (11, .union 21 100),
  (10, .union 22 102),
  (4, .union 22 386),
  (19, .union 25 98),
  (5, .union 25 100),
  (2, .union 25 120),
  (2, .union 25 385),
  (2, .union 26 98),
  (4, .union 26 100),
  (7, .union 26 102),
  (4, .union 26 385),
  (2, .union 26 386),
  (4, .union 26 388),
  (1, .union 26 389),
  (1, .union 26 408),
  (3, .union 27 385),
  (12, .union 27 387),
  (2, .union 28 100),
  (17, .union 28 385),
  (7, .union 28 386),
  (2, .union 28 388),
  (10, .union 29 97),
  (3, .union 29 385),
  (3, .union 29 387),
  (7, .union 30 120),
  (9, .union 30 390),
  (15, .union 97 400),
  (8, .union 98 388),
  (15, .union 99 386),
  (2, .union 99 387),
  (8, .union 100 390),
  (4, .union 101 120),
  (14, .union 101 389),
  (1, .union 102 120),
  (1, .union 120 408),
  (3, .union 389 480),
  (16, .union 408 480),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (4, .score 4),
  (4, .score 5),
  (4, .score 7),
  (156, .known 511),
  (105, .known 510),
  (105, .known 509),
  (105, .known 507),
  (138, .known 503),
  (10, .rank 6),
  (62, .rank 7)
]
private def lpNode51_1 : ShapeUnsat lpShape51 1 lpAssume51_1 := .leaf lpCombo51_1 (by decide +kernel)

def lpProof51 : ShapeUnsat lpShape51 1 [] := lpNode51_1

end UnionClosedBoundary.NineMask
