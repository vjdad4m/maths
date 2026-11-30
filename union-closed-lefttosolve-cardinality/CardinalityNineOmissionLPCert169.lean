import CardinalityNineOmissionProofTree

namespace UnionClosedBoundary.NineMask
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def lpShape169 : OmissionShape := [(1,1), (1,4), (2,0)]

private def lpAssume169_1 : List (ℕ × Bool) := []
private def lpCombo169_1 : ShapeLPCombo := [
  (22, .unit 0),
  (15, .union 11 104),
  (5, .union 11 392),
  (7, .union 11 464),
  (17, .union 19 112),
  (5, .union 19 400),
  (6, .union 19 424),
  (6, .union 26 448),
  (4, .union 27 416),
  (19, .union 35 56),
  (4, .union 35 456),
  (3, .union 35 464),
  (2, .union 35 508),
  (5, .union 42 392),
  (1, .union 42 400),
  (1, .union 43 400),
  (3, .union 43 448),
  (6, .union 50 392),
  (4, .union 51 448),
  (3, .union 56 448),
  (17, .union 67 88),
  (5, .union 67 112),
  (5, .union 67 448),
  (6, .union 74 400),
  (4, .union 75 400),
  (6, .union 82 416),
  (4, .union 83 416),
  (4, .union 88 104),
  (5, .union 98 416),
  (4, .union 99 392),
  (2, .union 104 400),
  (2, .union 386 392),
  (2, .union 386 400),
  (6, .union 386 408),
  (2, .union 386 416),
  (2, .union 386 424),
  (3, .union 386 432),
  (2, .union 386 448),
  (3, .union 386 480),
  (5, .union 387 416),
  (20, .union 387 508),
  (1, .union 392 464),
  (15, .union 392 480),
  (3, .union 400 424),
  (14, .union 400 456),
  (12, .union 408 416),
  (7, .union 424 464),
  (15, .union 432 448),
  (5, .score 1),
  (3, .score 3),
  (3, .score 4),
  (3, .score 5),
  (3, .score 6),
  (4, .score 7),
  (173, .known 511),
  (174, .known 510),
  (174, .known 507),
  (49, .rank 6),
  (95, .rank 7)
]
private def lpNode169_1 : ShapeUnsat lpShape169 1 lpAssume169_1 := .leaf lpCombo169_1 (by decide +kernel)

def lpProof169 : ShapeUnsat lpShape169 1 [] := lpNode169_1

end UnionClosedBoundary.NineMask
