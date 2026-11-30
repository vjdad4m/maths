import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape49 : OmissionShape := [(1,0), (1,0), (1,0), (1,1), (1,1), (2,0)]

private def lpAssume49_1 : List (ℕ × Bool) := []
private def lpCombo49_1 : ShapeLPCombo := [
  (15, .unit 0),
  (1, .union 7 29),
  (2, .union 7 98),
  (8, .union 7 400),
  (13, .union 7 448),
  (13, .union 19 97),
  (13, .union 21 98),
  (11, .union 22 390),
  (1, .union 22 391),
  (3, .union 25 70),
  (2, .union 25 88),
  (4, .union 25 97),
  (11, .union 25 99),
  (3, .union 25 387),
  (8, .union 26 69),
  (4, .union 26 98),
  (11, .union 26 102),
  (5, .union 27 88),
  (2, .union 27 98),
  (1, .union 27 100),
  (6, .union 27 387),
  (2, .union 28 88),
  (2, .union 28 98),
  (4, .union 28 100),
  (13, .union 28 101),
  (1, .union 28 388),
  (3, .union 29 102),
  (10, .union 29 385),
  (4, .union 30 69),
  (10, .union 30 388),
  (13, .union 67 389),
  (10, .union 70 388),
  (1, .union 88 385),
  (1, .union 97 385),
  (5, .union 97 387),
  (1, .union 98 390),
  (3, .union 99 385),
  (6, .union 100 385),
  (9, .union 100 386),
  (1, .union 100 388),
  (4, .union 100 389),
  (11, .union 112 386),
  (3, .union 120 385),
  (3, .union 120 386),
  (3, .union 120 388),
  (1, .union 120 408),
  (1, .union 385 408),
  (1, .union 386 408),
  (1, .union 386 480),
  (2, .union 387 480),
  (5, .union 390 400),
  (11, .union 408 480),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (3, .score 4),
  (3, .score 6),
  (3, .score 7),
  (131, .known 511),
  (90, .known 510),
  (90, .known 509),
  (90, .known 507),
  (116, .known 503),
  (116, .known 479),
  (13, .rank 6),
  (51, .rank 7)
]
private def lpNode49_1 : ShapeUnsat lpShape49 1 lpAssume49_1 := .leaf lpCombo49_1 (by decide +kernel)

def lpProof49 : ShapeUnsat lpShape49 1 [] := lpNode49_1

end UnionClosedBoundary.NineMask
