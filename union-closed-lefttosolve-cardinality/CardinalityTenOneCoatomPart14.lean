import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape56 : OmissionShape := [(1,1), (2,0), (2,1), (3,0)]
private def tenOneFix56_1 : List (ℕ × Bool) := []
private def tenOneCombo56_1 : ShapeLPCombo 10 := [
  (39, .unit 0),
  (6, .union 14 112),
  (2, .union 14 896),
  (26, .union 14 908),
  (39, .union 15 112),
  (4, .union 67 112),
  (32, .union 76 896),
  (9, .union 112 896),
  (4, .union 112 898),
  (17, .union 112 908),
  (39, .union 124 896),
  (11, .score 1),
  (7, .score 2),
  (11, .score 6),
  (11, .score 7),
  (391, .known 1023),
  (352, .known 1022)
]
private def tenOneBranch56_1 : LPProof 10 tenOneShape56 (shapeKnown 10 tenOneShape56) tenOneFix56_1 := .leaf tenOneCombo56_1 (by decide +kernel)
def tenOneProof56 : LPProof 10 tenOneShape56 (shapeKnown 10 tenOneShape56) [] := tenOneBranch56_1
def tenOneShape57 : OmissionShape := [(1,1), (2,0), (2,4)]
private def tenOneFix57_1 : List (ℕ × Bool) := []
private def tenOneCombo57_1 : ShapeLPCombo 10 := [
  (30, .unit 0),
  (16, .union 14 204),
  (1, .union 14 268),
  (1, .union 14 524),
  (15, .union 14 588),
  (5, .union 15 76),
  (5, .union 15 140),
  (5, .union 15 268),
  (22, .union 15 780),
  (1, .union 15 896),
  (7, .union 67 140),
  (5, .union 67 268),
  (22, .union 67 332),
  (34, .union 76 259),
  (4, .union 76 396),
  (4, .union 76 515),
  (3, .union 76 642),
  (7, .union 76 780),
  (4, .union 131 396),
  (30, .union 131 652),
  (3, .union 140 578),
  (15, .union 140 588),
  (28, .union 140 832),
  (3, .union 194 524),
  (11, .union 204 268),
  (3, .union 204 896),
  (3, .union 268 515),
  (19, .union 268 704),
  (12, .union 268 896),
  (3, .union 322 524),
  (8, .union 332 524),
  (3, .union 386 524),
  (22, .union 396 515),
  (28, .union 448 524),
  (5, .union 515 524),
  (3, .union 524 770),
  (3, .union 524 896),
  (8, .union 704 896),
  (8, .score 1),
  (5, .score 2),
  (4, .score 6),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (299, .known 1023),
  (269, .known 1022)
]
private def tenOneBranch57_1 : LPProof 10 tenOneShape57 (shapeKnown 10 tenOneShape57) tenOneFix57_1 := .leaf tenOneCombo57_1 (by decide +kernel)
def tenOneProof57 : LPProof 10 tenOneShape57 (shapeKnown 10 tenOneShape57) [] := tenOneBranch57_1
def tenOneShape58 : OmissionShape := [(1,1), (2,0), (3,0), (3,0)]
private def tenOneFix58_1 : List (ℕ × Bool) := []
private def tenOneCombo58_1 : ShapeLPCombo 10 := [
  (40, .unit 0),
  (33, .union 14 112),
  (2, .union 15 112),
  (35, .union 15 896),
  (5, .union 112 896),
  (4, .union 112 898),
  (40, .union 112 908),
  (4, .union 114 896),
  (40, .union 124 896),
  (11, .score 1),
  (7, .score 2),
  (11, .score 4),
  (11, .score 7),
  (399, .known 1023),
  (359, .known 1022)
]
private def tenOneBranch58_1 : LPProof 10 tenOneShape58 (shapeKnown 10 tenOneShape58) tenOneFix58_1 := .leaf tenOneCombo58_1 (by decide +kernel)
def tenOneProof58 : LPProof 10 tenOneShape58 (shapeKnown 10 tenOneShape58) [] := tenOneBranch58_1
def tenOneShape59 : OmissionShape := [(1,1), (2,0), (3,3)]
private def tenOneFix59_1 : List (ℕ × Bool) := []
private def tenOneCombo59_1 : ShapeLPCombo 10 := [
  (40, .unit 0),
  (4, .union 14 524),
  (37, .union 131 140),
  (4, .union 131 268),
  (3, .union 140 259),
  (33, .union 259 524),
  (5, .union 259 1008),
  (35, .union 268 896),
  (41, .union 515 1008),
  (2, .union 524 1008),
  (11, .score 1),
  (11, .score 2),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (397, .known 1023),
  (358, .known 1022)
]
private def tenOneBranch59_1 : LPProof 10 tenOneShape59 (shapeKnown 10 tenOneShape59) tenOneFix59_1 := .leaf tenOneCombo59_1 (by decide +kernel)
def tenOneProof59 : LPProof 10 tenOneShape59 (shapeKnown 10 tenOneShape59) [] := tenOneBranch59_1

end UnionClosedBoundary.FiniteMask
