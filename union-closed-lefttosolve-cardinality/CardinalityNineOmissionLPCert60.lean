import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape60 : OmissionShape := [(1,0), (1,0), (1,0), (2,0), (2,0), (2,0)]

private def lpAssume60_1 : List (ℕ × Bool) := []
private def lpCombo60_1 : ShapeLPCombo := [
  (21, .unit 0),
  (4, .union 7 25),
  (1, .union 7 30),
  (5, .union 7 100),
  (6, .union 7 120),
  (5, .union 7 386),
  (6, .union 7 408),
  (6, .union 7 480),
  (5, .union 25 98),
  (26, .union 25 388),
  (2, .union 26 97),
  (25, .union 26 385),
  (8, .union 26 388),
  (1, .union 26 408),
  (20, .union 27 99),
  (7, .union 28 97),
  (7, .union 28 98),
  (1, .union 28 120),
  (19, .union 28 390),
  (1, .union 28 408),
  (19, .union 29 101),
  (1, .union 29 408),
  (19, .union 30 102),
  (1, .union 97 120),
  (1, .union 97 385),
  (5, .union 97 386),
  (20, .union 97 389),
  (1, .union 98 120),
  (3, .union 98 385),
  (1, .union 98 386),
  (18, .union 98 387),
  (1, .union 98 390),
  (6, .union 100 385),
  (24, .union 100 386),
  (1, .union 100 390),
  (1, .union 100 480),
  (1, .union 101 480),
  (1, .union 102 388),
  (5, .union 120 408),
  (10, .union 120 480),
  (1, .union 385 408),
  (2, .union 387 408),
  (6, .union 408 480),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (5, .score 3),
  (5, .score 5),
  (5, .score 7),
  (191, .known 511),
  (128, .known 510),
  (128, .known 509),
  (128, .known 507),
  (9, .rank 6),
  (74, .rank 7)
]
private def lpNode60_1 : ShapeUnsat lpShape60 1 lpAssume60_1 := .leaf lpCombo60_1 (by decide +kernel)

def lpProof60 : ShapeUnsat lpShape60 1 [] := lpNode60_1

end UnionClosedBoundary.NineMask
