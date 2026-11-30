import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape72 : OmissionShape := [(1,1), (3,0), (3,2)]
private def tenOneFix72_1 : List (ℕ × Bool) := []
private def tenOneCombo72_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (12, .union 28 259),
  (12, .union 28 515),
  (48, .union 28 992),
  (26, .union 259 515),
  (10, .score 1),
  (14, .score 2),
  (10, .score 8),
  (10, .score 9),
  (430, .known 1023),
  (387, .known 1022)
]
private def tenOneBranch72_1 : LPProof 10 tenOneShape72 (shapeKnown 10 tenOneShape72) tenOneFix72_1 := .leaf tenOneCombo72_1 (by decide +kernel)
def tenOneProof72 : LPProof 10 tenOneShape72 (shapeKnown 10 tenOneShape72) [] := tenOneBranch72_1
def tenOneShape73 : OmissionShape := [(1,1), (3,0), (4,1)]
private def tenOneFix73_1 : List (ℕ × Bool) := []
private def tenOneCombo73_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (37, .union 28 992),
  (2, .union 30 515),
  (2, .union 30 992),
  (7, .union 515 992),
  (4, .score 1),
  (21, .score 2),
  (21, .score 9),
  (455, .known 1023),
  (407, .known 1022)
]
private def tenOneBranch73_1 : LPProof 10 tenOneShape73 (shapeKnown 10 tenOneShape73) tenOneFix73_1 := .leaf tenOneCombo73_1 (by decide +kernel)
def tenOneProof73 : LPProof 10 tenOneShape73 (shapeKnown 10 tenOneShape73) [] := tenOneBranch73_1
def tenOneShape74 : OmissionShape := [(1,1), (3,0), (5,0)]
private def tenOneFix74_1 : List (ℕ × Bool) := []
private def tenOneCombo74_1 : ShapeLPCombo 10 := [
  (46, .unit 0),
  (35, .union 28 992),
  (6, .union 30 992),
  (2, .union 31 992),
  (4, .score 1),
  (21, .score 2),
  (21, .score 5),
  (457, .known 1023),
  (407, .known 1022)
]
private def tenOneBranch74_1 : LPProof 10 tenOneShape74 (shapeKnown 10 tenOneShape74) tenOneFix74_1 := .leaf tenOneCombo74_1 (by decide +kernel)
def tenOneProof74 : LPProof 10 tenOneShape74 (shapeKnown 10 tenOneShape74) [] := tenOneBranch74_1
def tenOneShape75 : OmissionShape := [(1,1), (3,1), (3,1)]
private def tenOneFix75_1 : List (ℕ × Bool) := []
private def tenOneCombo75_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (4, .union 35 60),
  (4, .union 35 960),
  (4, .union 60 515),
  (33, .union 60 960),
  (4, .union 515 960),
  (4, .score 1),
  (21, .score 5),
  (21, .score 9),
  (453, .known 1023),
  (407, .known 1022)
]
private def tenOneBranch75_1 : LPProof 10 tenOneShape75 (shapeKnown 10 tenOneShape75) tenOneFix75_1 := .leaf tenOneCombo75_1 (by decide +kernel)
def tenOneProof75 : LPProof 10 tenOneShape75 (shapeKnown 10 tenOneShape75) [] := tenOneBranch75_1

end UnionClosedBoundary.FiniteMask
