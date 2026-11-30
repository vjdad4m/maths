import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape52 : OmissionShape := [(1,1), (2,0), (2,0), (2,2)]
private def tenOneFix52_1 : List (ℕ × Bool) := []
private def tenOneCombo52_1 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (19, .union 14 515),
  (12, .union 14 524),
  (2, .union 15 304),
  (33, .union 15 560),
  (19, .union 50 268),
  (1, .union 50 515),
  (12, .union 50 960),
  (17, .union 51 259),
  (18, .union 51 560),
  (40, .union 60 960),
  (5, .union 259 515),
  (15, .union 259 960),
  (23, .union 268 515),
  (39, .union 304 524),
  (8, .score 1),
  (8, .score 2),
  (8, .score 4),
  (7, .score 8),
  (5, .score 9),
  (354, .known 1023),
  (319, .known 1022)
]
private def tenOneBranch52_1 : LPProof 10 tenOneShape52 (shapeKnown 10 tenOneShape52) tenOneFix52_1 := .leaf tenOneCombo52_1 (by decide +kernel)
def tenOneProof52 : LPProof 10 tenOneShape52 (shapeKnown 10 tenOneShape52) [] := tenOneBranch52_1
def tenOneShape53 : OmissionShape := [(1,1), (2,0), (2,0), (3,1)]
private def tenOneFix53_1 : List (ℕ × Bool) := []
private def tenOneCombo53_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (31, .union 14 960),
  (12, .union 15 50),
  (22, .union 15 51),
  (9, .union 50 524),
  (10, .union 50 960),
  (3, .union 51 60),
  (9, .union 51 560),
  (44, .union 60 960),
  (10, .score 1),
  (9, .score 2),
  (9, .score 4),
  (13, .score 9),
  (409, .known 1023),
  (368, .known 1022)
]
private def tenOneBranch53_1 : LPProof 10 tenOneShape53 (shapeKnown 10 tenOneShape53) tenOneFix53_1 := .leaf tenOneCombo53_1 (by decide +kernel)
def tenOneProof53 : LPProof 10 tenOneShape53 (shapeKnown 10 tenOneShape53) [] := tenOneBranch53_1
def tenOneShape54 : OmissionShape := [(1,1), (2,0), (2,0), (4,0)]
private def tenOneFix54_1 : List (ℕ × Bool) := []
private def tenOneCombo54_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (32, .union 14 960),
  (3, .union 15 51),
  (32, .union 15 60),
  (32, .union 50 960),
  (5, .union 51 60),
  (27, .union 51 960),
  (10, .score 1),
  (9, .score 2),
  (9, .score 4),
  (13, .score 6),
  (414, .known 1023),
  (372, .known 1022)
]
private def tenOneBranch54_1 : LPProof 10 tenOneShape54 (shapeKnown 10 tenOneShape54) tenOneFix54_1 := .leaf tenOneCombo54_1 (by decide +kernel)
def tenOneProof54 : LPProof 10 tenOneShape54 (shapeKnown 10 tenOneShape54) [] := tenOneBranch54_1
def tenOneShape55 : OmissionShape := [(1,1), (2,0), (2,1), (2,1)]
private def tenOneFix55_1 : List (ℕ × Bool) := []
private def tenOneCombo55_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (1, .union 14 112),
  (33, .union 14 908),
  (1, .union 15 67),
  (34, .union 15 112),
  (3, .union 15 898),
  (1, .union 67 896),
  (6, .union 67 908),
  (31, .union 76 896),
  (3, .union 112 515),
  (31, .union 112 524),
  (9, .union 112 896),
  (3, .union 114 515),
  (38, .union 124 896),
  (10, .score 1),
  (7, .score 2),
  (11, .score 6),
  (11, .score 9),
  (383, .known 1023),
  (345, .known 1022)
]
private def tenOneBranch55_1 : LPProof 10 tenOneShape55 (shapeKnown 10 tenOneShape55) tenOneFix55_1 := .leaf tenOneCombo55_1 (by decide +kernel)
def tenOneProof55 : LPProof 10 tenOneShape55 (shapeKnown 10 tenOneShape55) [] := tenOneBranch55_1

end UnionClosedBoundary.FiniteMask
