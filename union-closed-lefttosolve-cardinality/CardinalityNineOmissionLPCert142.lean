import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape142 : OmissionShape := [(1,0), (1,3), (1,3)]

private def lpAssume142_1 : List (ℕ × Bool) := []
private def lpCombo142_1 : ShapeLPCombo := [
  (17, .unit 0),
  (7, .union 13 81),
  (5, .union 13 200),
  (8, .union 13 448),
  (20, .union 21 321),
  (4, .union 25 148),
  (15, .union 25 385),
  (6, .union 28 88),
  (8, .union 28 200),
  (2, .union 28 480),
  (6, .union 30 76),
  (7, .union 30 152),
  (4, .union 30 276),
  (10, .union 69 145),
  (3, .union 69 200),
  (7, .union 69 265),
  (15, .union 73 273),
  (4, .union 73 385),
  (6, .union 76 324),
  (4, .union 76 448),
  (13, .union 81 265),
  (8, .union 84 152),
  (7, .union 84 280),
  (6, .union 88 137),
  (3, .union 88 400),
  (12, .union 133 208),
  (7, .union 133 400),
  (1, .union 137 276),
  (9, .union 137 324),
  (3, .union 137 448),
  (5, .union 140 273),
  (10, .union 140 328),
  (9, .union 145 388),
  (11, .union 148 261),
  (15, .union 193 268),
  (4, .union 193 400),
  (15, .union 196 392),
  (1, .union 208 336),
  (1, .union 208 480),
  (8, .union 261 336),
  (5, .union 276 328),
  (6, .union 276 388),
  (8, .union 280 480),
  (5, .union 336 480),
  (2, .score 0),
  (3, .score 2),
  (3, .score 3),
  (3, .score 4),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (153, .known 511),
  (104, .known 510),
  (136, .known 509),
  (136, .known 479),
  (2, .rank 5),
  (37, .rank 6),
  (81, .rank 7)
]
private def lpNode142_1 : ShapeUnsat lpShape142 1 lpAssume142_1 := .leaf lpCombo142_1 (by decide +kernel)

def lpProof142 : ShapeUnsat lpShape142 1 [] := lpNode142_1

end UnionClosedBoundary.NineMask
