import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape155 : OmissionShape := [(1,1), (1,1), (1,4)]

private def lpAssume155_1 : List (ℕ × Bool) := []
private def lpCombo155_1 : ShapeLPCombo := [
  (18, .unit 0),
  (3, .union 11 35),
  (2, .union 11 131),
  (9, .union 11 162),
  (3, .union 11 259),
  (2, .union 11 291),
  (3, .union 14 44),
  (9, .union 14 108),
  (3, .union 14 140),
  (3, .union 14 268),
  (1, .union 14 322),
  (18, .union 15 224),
  (3, .union 15 352),
  (6, .union 35 168),
  (9, .union 35 332),
  (1, .union 35 392),
  (8, .union 35 416),
  (1, .union 44 195),
  (4, .union 44 322),
  (3, .union 44 328),
  (5, .union 44 352),
  (9, .union 44 387),
  (2, .union 44 396),
  (9, .union 67 200),
  (8, .union 67 392),
  (9, .union 67 416),
  (9, .union 76 194),
  (9, .union 76 290),
  (9, .union 76 386),
  (9, .union 98 268),
  (3, .union 99 300),
  (6, .union 99 328),
  (9, .union 104 131),
  (3, .union 131 291),
  (9, .union 131 296),
  (4, .union 131 448),
  (9, .union 140 323),
  (10, .union 140 352),
  (5, .union 140 448),
  (3, .union 163 259),
  (6, .union 163 268),
  (3, .union 168 259),
  (9, .union 172 268),
  (8, .union 195 259),
  (9, .union 204 259),
  (3, .union 259 448),
  (4, .union 291 396),
  (6, .union 300 448),
  (3, .union 322 396),
  (4, .score 1),
  (4, .score 3),
  (3, .score 5),
  (3, .score 6),
  (3, .score 7),
  (3, .score 8),
  (158, .known 511),
  (141, .known 510),
  (141, .known 507),
  (141, .known 495),
  (5, .rank 5),
  (40, .rank 6),
  (66, .rank 7)
]
private def lpNode155_1 : ShapeUnsat lpShape155 1 lpAssume155_1 := .leaf lpCombo155_1 (by decide +kernel)

def lpProof155 : ShapeUnsat lpShape155 1 [] := lpNode155_1

end UnionClosedBoundary.NineMask
