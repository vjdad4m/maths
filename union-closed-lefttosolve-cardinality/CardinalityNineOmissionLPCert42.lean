import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape42 : OmissionShape := [(1,0), (1,0), (1,0), (1,0), (2,0), (2,1)]

private def lpAssume42_1 : List (ℕ × Bool) := []
private def lpCombo42_1 : ShapeLPCombo := [
  (19, .unit 0),
  (9, .union 7 60),
  (8, .union 7 449),
  (3, .union 7 451),
  (5, .union 7 452),
  (3, .union 7 454),
  (9, .union 11 58),
  (1, .union 11 60),
  (5, .union 11 450),
  (12, .union 11 456),
  (3, .union 11 457),
  (5, .union 13 57),
  (4, .union 13 262),
  (16, .union 13 449),
  (3, .union 13 453),
  (9, .union 14 57),
  (13, .union 14 452),
  (3, .union 14 458),
  (3, .union 14 460),
  (4, .union 15 50),
  (11, .union 15 53),
  (4, .union 49 60),
  (6, .union 49 261),
  (20, .union 49 448),
  (5, .union 50 268),
  (20, .union 50 450),
  (9, .union 51 54),
  (6, .union 51 304),
  (5, .union 52 58),
  (5, .union 52 266),
  (13, .union 52 448),
  (6, .union 52 452),
  (4, .union 53 259),
  (4, .union 54 56),
  (2, .union 54 259),
  (5, .union 56 265),
  (4, .union 56 448),
  (13, .union 56 456),
  (3, .union 56 496),
  (1, .union 58 266),
  (1, .union 60 262),
  (2, .score 0),
  (2, .score 1),
  (2, .score 2),
  (2, .score 3),
  (4, .score 4),
  (6, .score 8),
  (170, .known 511),
  (114, .known 510),
  (114, .known 509),
  (114, .known 507),
  (114, .known 503),
  (7, .rank 6),
  (66, .rank 7)
]
private def lpNode42_1 : ShapeUnsat lpShape42 1 lpAssume42_1 := .leaf lpCombo42_1 (by decide +kernel)

def lpProof42 : ShapeUnsat lpShape42 1 [] := lpNode42_1

end UnionClosedBoundary.NineMask
