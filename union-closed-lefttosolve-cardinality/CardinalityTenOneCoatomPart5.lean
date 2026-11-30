import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape20 : OmissionShape := [(1,0), (2,1), (2,4)]
private def tenOneFix20_1 : List (ℕ × Bool) := []
private def tenOneCombo20_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (40, .union 14 193),
  (14, .union 14 385),
  (8, .union 14 769),
  (5, .union 14 832),
  (9, .union 15 577),
  (32, .union 15 769),
  (36, .union 78 321),
  (4, .union 142 641),
  (32, .union 142 896),
  (31, .union 270 704),
  (5, .union 270 832),
  (4, .union 321 896),
  (26, .union 385 832),
  (31, .union 448 577),
  (5, .union 448 704),
  (36, .union 526 641),
  (5, .score 0),
  (11, .score 3),
  (5, .score 6),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (364, .known 1023),
  (240, .known 1022)
]
private def tenOneBranch20_1 : LPProof 10 tenOneShape20 (shapeKnown 10 tenOneShape20) tenOneFix20_1 := .leaf tenOneCombo20_1 (by decide +kernel)
def tenOneProof20 : LPProof 10 tenOneShape20 (shapeKnown 10 tenOneShape20) [] := tenOneBranch20_1
def tenOneShape21 : OmissionShape := [(1,0), (2,1), (3,0), (3,0)]
private def tenOneFix21_1 : List (ℕ × Bool) := []
private def tenOneCombo21_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (21, .union 14 113),
  (31, .union 14 897),
  (26, .union 15 112),
  (9, .union 15 113),
  (26, .union 15 896),
  (42, .union 112 896),
  (52, .union 113 897),
  (5, .score 1),
  (9, .score 3),
  (12, .score 4),
  (12, .score 7),
  (377, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch21_1 : LPProof 10 tenOneShape21 (shapeKnown 10 tenOneShape21) tenOneFix21_1 := .leaf tenOneCombo21_1 (by decide +kernel)
def tenOneProof21 : LPProof 10 tenOneShape21 (shapeKnown 10 tenOneShape21) [] := tenOneBranch21_1
def tenOneShape22 : OmissionShape := [(1,0), (2,1), (3,3)]
private def tenOneFix22_1 : List (ℕ × Bool) := []
private def tenOneCombo22_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (38, .union 14 641),
  (27, .union 14 769),
  (38, .union 15 385),
  (13, .union 15 769),
  (2, .union 385 641),
  (3, .score 0),
  (2, .score 1),
  (14, .score 3),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (446, .known 1023),
  (348, .known 1022)
]
private def tenOneBranch22_1 : LPProof 10 tenOneShape22 (shapeKnown 10 tenOneShape22) tenOneFix22_1 := .leaf tenOneCombo22_1 (by decide +kernel)
def tenOneProof22 : LPProof 10 tenOneShape22 (shapeKnown 10 tenOneShape22) [] := tenOneBranch22_1
def tenOneShape23 : OmissionShape := [(1,0), (2,1), (4,2)]
private def tenOneFix23_1 : List (ℕ × Bool) := []
private def tenOneCombo23_1 : ShapeLPCombo 10 := [
  (47, .unit 0),
  (20, .union 14 769),
  (6, .union 14 1009),
  (17, .union 15 1008),
  (10, .union 15 1009),
  (8, .score 1),
  (15, .score 3),
  (12, .score 8),
  (12, .score 9),
  (433, .known 1023),
  (420, .known 1022)
]
private def tenOneBranch23_1 : LPProof 10 tenOneShape23 (shapeKnown 10 tenOneShape23) tenOneFix23_1 := .leaf tenOneCombo23_1 (by decide +kernel)
def tenOneProof23 : LPProof 10 tenOneShape23 (shapeKnown 10 tenOneShape23) [] := tenOneBranch23_1

end UnionClosedBoundary.FiniteMask
