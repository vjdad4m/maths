import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape12 : OmissionShape := [(1,0), (2,0), (3,0), (4,0)]
private def tenOneFix12_1 : List (ℕ × Bool) := []
private def tenOneCombo12_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (42, .union 7 56),
  (3, .union 7 62),
  (16, .union 7 960),
  (40, .union 7 961),
  (16, .union 56 960),
  (37, .union 57 960),
  (4, .score 0),
  (7, .score 1),
  (17, .score 3),
  (17, .score 6),
  (435, .known 1023),
  (325, .known 1022)
]
private def tenOneBranch12_1 : LPProof 10 tenOneShape12 (shapeKnown 10 tenOneShape12) tenOneFix12_1 := .leaf tenOneCombo12_1 (by decide +kernel)
def tenOneProof12 : LPProof 10 tenOneShape12 (shapeKnown 10 tenOneShape12) [] := tenOneBranch12_1
def tenOneShape13 : OmissionShape := [(1,0), (2,0), (3,4)]
private def tenOneFix13_1 : List (ℕ × Bool) := []
private def tenOneCombo13_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (1, .union 7 385),
  (18, .union 7 448),
  (25, .union 7 577),
  (2, .union 70 577),
  (35, .union 70 769),
  (37, .union 134 385),
  (21, .union 193 832),
  (20, .union 193 896),
  (34, .union 262 704),
  (3, .union 262 769),
  (3, .union 321 448),
  (17, .union 321 518),
  (18, .union 321 641),
  (3, .union 321 769),
  (1, .union 385 769),
  (3, .union 385 896),
  (13, .union 448 832),
  (20, .union 518 641),
  (3, .union 577 641),
  (11, .union 577 896),
  (5, .score 0),
  (11, .score 1),
  (6, .score 6),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (382, .known 1023),
  (256, .known 1022)
]
private def tenOneBranch13_1 : LPProof 10 tenOneShape13 (shapeKnown 10 tenOneShape13) tenOneFix13_1 := .leaf tenOneCombo13_1 (by decide +kernel)
def tenOneProof13 : LPProof 10 tenOneShape13 (shapeKnown 10 tenOneShape13) [] := tenOneBranch13_1
def tenOneShape14 : OmissionShape := [(1,0), (2,0), (4,3)]
private def tenOneFix14_1 : List (ℕ × Bool) := []
private def tenOneCombo14_1 : ShapeLPCombo 10 := [
  (46, .unit 0),
  (46, .union 7 769),
  (7, .union 262 641),
  (7, .union 385 518),
  (32, .union 385 641),
  (3, .score 0),
  (17, .score 1),
  (9, .score 7),
  (8, .score 8),
  (8, .score 9),
  (458, .known 1023),
  (358, .known 1022)
]
private def tenOneBranch14_1 : LPProof 10 tenOneShape14 (shapeKnown 10 tenOneShape14) tenOneFix14_1 := .leaf tenOneCombo14_1 (by decide +kernel)
def tenOneProof14 : LPProof 10 tenOneShape14 (shapeKnown 10 tenOneShape14) [] := tenOneBranch14_1
def tenOneShape15 : OmissionShape := [(1,0), (2,0), (5,2)]
private def tenOneFix15_1 : List (ℕ × Bool) := []
private def tenOneCombo15_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (14, .union 7 769),
  (14, .union 7 1016),
  (1, .score 0),
  (22, .score 1),
  (20, .score 8),
  (5, .score 9),
  (462, .known 1023),
  (414, .known 1022)
]
private def tenOneBranch15_1 : LPProof 10 tenOneShape15 (shapeKnown 10 tenOneShape15) tenOneFix15_1 := .leaf tenOneCombo15_1 (by decide +kernel)
def tenOneProof15 : LPProof 10 tenOneShape15 (shapeKnown 10 tenOneShape15) [] := tenOneBranch15_1

end UnionClosedBoundary.FiniteMask
