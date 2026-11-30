import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape147 : OmissionShape := [(1,0), (1,4), (2,1)]

private def lpAssume147_1 : List (ℕ × Bool) := []
private def lpCombo147_1 : ShapeLPCombo := [
  (25, .unit 0),
  (1, .union 13 41),
  (7, .union 13 49),
  (3, .union 13 52),
  (16, .union 13 448),
  (1, .union 21 25),
  (11, .union 21 41),
  (16, .union 21 449),
  (10, .union 25 37),
  (1, .union 25 49),
  (10, .union 25 448),
  (6, .union 25 456),
  (1, .union 28 37),
  (2, .union 28 44),
  (1, .union 28 52),
  (20, .union 28 464),
  (16, .union 37 452),
  (16, .union 41 448),
  (3, .union 44 49),
  (6, .union 44 448),
  (14, .union 44 480),
  (1, .union 49 52),
  (13, .union 49 449),
  (3, .union 49 464),
  (5, .union 52 452),
  (3, .union 52 464),
  (12, .union 52 480),
  (5, .union 56 452),
  (20, .union 56 456),
  (3, .score 0),
  (4, .score 2),
  (4, .score 3),
  (4, .score 4),
  (4, .score 5),
  (7, .score 8),
  (223, .known 511),
  (143, .known 510),
  (198, .known 509),
  (7, .rank 5),
  (41, .rank 6),
  (120, .rank 7)
]
private def lpNode147_1 : ShapeUnsat lpShape147 1 lpAssume147_1 := .leaf lpCombo147_1 (by decide +kernel)

def lpProof147 : ShapeUnsat lpShape147 1 [] := lpNode147_1

end UnionClosedBoundary.NineMask
