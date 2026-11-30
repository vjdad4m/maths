import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape16 : OmissionShape := [(1,0), (2,0), (6,1)]
private def tenOneFix16_1 : List (ℕ × Bool) := []
private def tenOneCombo16_1 : ShapeLPCombo 10 := [
  (49, .unit 0),
  (24, .union 7 1016),
  (1, .score 0),
  (23, .score 1),
  (20, .score 3),
  (5, .score 9),
  (465, .known 1023),
  (413, .known 1022)
]
private def tenOneBranch16_1 : LPProof 10 tenOneShape16 (shapeKnown 10 tenOneShape16) tenOneFix16_1 := .leaf tenOneCombo16_1 (by decide +kernel)
def tenOneProof16 : LPProof 10 tenOneShape16 (shapeKnown 10 tenOneShape16) [] := tenOneBranch16_1
def tenOneShape17 : OmissionShape := [(1,0), (2,0), (7,0)]
private def tenOneFix17_1 : List (ℕ × Bool) := []
private def tenOneCombo17_1 : ShapeLPCombo 10 := [
  (49, .unit 0),
  (24, .union 7 1016),
  (1, .score 0),
  (23, .score 1),
  (24, .score 3),
  (465, .known 1023),
  (413, .known 1022)
]
private def tenOneBranch17_1 : LPProof 10 tenOneShape17 (shapeKnown 10 tenOneShape17) tenOneFix17_1 := .leaf tenOneCombo17_1 (by decide +kernel)
def tenOneProof17 : LPProof 10 tenOneShape17 (shapeKnown 10 tenOneShape17) [] := tenOneBranch17_1
def tenOneShape18 : OmissionShape := [(1,0), (2,1), (2,1), (2,1)]
private def tenOneFix18_1 : List (ℕ × Bool) := []
private def tenOneCombo18_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (7, .union 14 113),
  (55, .union 14 896),
  (66, .union 15 112),
  (7, .union 15 896),
  (1, .union 15 897),
  (72, .union 113 897),
  (2, .score 1),
  (11, .score 3),
  (1, .score 4),
  (11, .score 6),
  (2, .score 7),
  (11, .score 9),
  (377, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch18_1 : LPProof 10 tenOneShape18 (shapeKnown 10 tenOneShape18) tenOneFix18_1 := .leaf tenOneCombo18_1 (by decide +kernel)
def tenOneProof18 : LPProof 10 tenOneShape18 (shapeKnown 10 tenOneShape18) [] := tenOneBranch18_1
def tenOneShape19 : OmissionShape := [(1,0), (2,1), (2,1), (3,0)]
private def tenOneFix19_1 : List (ℕ × Bool) := []
private def tenOneCombo19_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (16, .union 14 112),
  (14, .union 14 113),
  (22, .union 14 896),
  (18, .union 15 896),
  (44, .union 15 897),
  (40, .union 112 896),
  (53, .union 113 897),
  (3, .score 1),
  (11, .score 3),
  (3, .score 4),
  (11, .score 6),
  (10, .score 7),
  (377, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch19_1 : LPProof 10 tenOneShape19 (shapeKnown 10 tenOneShape19) tenOneFix19_1 := .leaf tenOneCombo19_1 (by decide +kernel)
def tenOneProof19 : LPProof 10 tenOneShape19 (shapeKnown 10 tenOneShape19) [] := tenOneBranch19_1

end UnionClosedBoundary.FiniteMask
