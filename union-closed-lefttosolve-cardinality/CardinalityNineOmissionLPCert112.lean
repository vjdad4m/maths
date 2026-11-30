import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape112 : OmissionShape := [(1,0), (1,1), (1,1), (1,3)]

private def lpAssume112_1 : List (ℕ × Bool) := []
private def lpCombo112_1 : ShapeLPCombo := [
  (16, .unit 0),
  (13, .union 7 81),
  (5, .union 7 273),
  (4, .union 7 321),
  (6, .union 7 344),
  (2, .union 21 69),
  (1, .union 21 70),
  (1, .union 22 261),
  (12, .union 22 321),
  (1, .union 23 321),
  (9, .union 25 193),
  (3, .union 25 262),
  (3, .union 25 400),
  (13, .union 25 448),
  (13, .union 28 89),
  (1, .union 29 198),
  (10, .union 30 262),
  (3, .union 30 326),
  (2, .union 30 336),
  (11, .union 69 88),
  (8, .union 70 88),
  (3, .union 70 135),
  (7, .union 70 153),
  (1, .union 70 280),
  (3, .union 70 388),
  (10, .union 71 193),
  (4, .union 71 281),
  (4, .union 88 262),
  (2, .union 89 198),
  (9, .union 133 145),
  (17, .union 134 280),
  (2, .union 134 281),
  (7, .union 135 385),
  (7, .union 152 273),
  (6, .union 152 281),
  (5, .union 152 324),
  (1, .union 152 390),
  (3, .union 153 263),
  (4, .union 196 480),
  (4, .union 208 321),
  (1, .union 216 324),
  (2, .union 216 385),
  (10, .union 261 480),
  (5, .union 262 336),
  (9, .union 263 385),
  (3, .union 280 326),
  (1, .union 408 449),
  (1, .score 0),
  (4, .score 2),
  (4, .score 4),
  (2, .score 6),
  (3, .score 7),
  (2, .score 8),
  (143, .known 511),
  (103, .known 510),
  (127, .known 509),
  (127, .known 503),
  (127, .known 479),
  (30, .rank 6),
  (57, .rank 7)
]
private def lpNode112_1 : ShapeUnsat lpShape112 1 lpAssume112_1 := .leaf lpCombo112_1 (by decide +kernel)

def lpProof112 : ShapeUnsat lpShape112 1 [] := lpNode112_1

end UnionClosedBoundary.NineMask
