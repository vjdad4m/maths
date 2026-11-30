import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape88 : OmissionShape := [(1,0), (1,0), (1,3), (2,1)]

private def lpAssume88_1 : List (ℕ × Bool) := []
private def lpCombo88_1 : ShapeLPCombo := [
  (21, .unit 0),
  (4, .union 11 50),
  (6, .union 11 51),
  (10, .union 11 259),
  (5, .union 11 451),
  (7, .union 11 464),
  (8, .union 19 41),
  (6, .union 19 43),
  (11, .union 19 60),
  (5, .union 19 451),
  (2, .union 19 456),
  (4, .union 25 35),
  (2, .union 25 56),
  (15, .union 25 480),
  (2, .union 26 50),
  (19, .union 26 450),
  (6, .union 27 35),
  (4, .union 35 449),
  (1, .union 35 451),
  (9, .union 35 456),
  (9, .union 35 464),
  (13, .union 41 448),
  (21, .union 42 448),
  (21, .union 49 449),
  (5, .union 50 448),
  (10, .union 50 450),
  (4, .union 56 449),
  (5, .union 56 456),
  (2, .score 0),
  (2, .score 1),
  (4, .score 3),
  (4, .score 4),
  (4, .score 5),
  (7, .score 8),
  (190, .known 511),
  (134, .known 510),
  (134, .known 509),
  (169, .known 507),
  (31, .rank 6),
  (87, .rank 7)
]
private def lpNode88_1 : ShapeUnsat lpShape88 1 lpAssume88_1 := .leaf lpCombo88_1 (by decide +kernel)

def lpProof88 : ShapeUnsat lpShape88 1 [] := lpNode88_1

end UnionClosedBoundary.NineMask
