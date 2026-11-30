import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape80 : OmissionShape := [(1,1), (5,3)]
private def tenOneFix80_1 : List (ℕ × Bool) := []
private def tenOneCombo80_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .score 1),
  (2, .score 2),
  (9, .score 7),
  (9, .score 8),
  (9, .score 9),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch80_1 : LPProof 10 tenOneShape80 (shapeKnown 10 tenOneShape80) tenOneFix80_1 := .leaf tenOneCombo80_1 (by decide +kernel)
def tenOneProof80 : LPProof 10 tenOneShape80 (shapeKnown 10 tenOneShape80) [] := tenOneBranch80_1
def tenOneShape81 : OmissionShape := [(1,1), (6,2)]
private def tenOneFix81_1 : List (ℕ × Bool) := []
private def tenOneCombo81_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (22, .score 1),
  (16, .score 2),
  (5, .score 8),
  (5, .score 9),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch81_1 : LPProof 10 tenOneShape81 (shapeKnown 10 tenOneShape81) tenOneFix81_1 := .leaf tenOneCombo81_1 (by decide +kernel)
def tenOneProof81 : LPProof 10 tenOneShape81 (shapeKnown 10 tenOneShape81) [] := tenOneBranch81_1
def tenOneShape82 : OmissionShape := [(1,1), (7,1)]
private def tenOneFix82_1 : List (ℕ × Bool) := []
private def tenOneCombo82_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (22, .score 1),
  (20, .score 2),
  (5, .score 9),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch82_1 : LPProof 10 tenOneShape82 (shapeKnown 10 tenOneShape82) tenOneFix82_1 := .leaf tenOneCombo82_1 (by decide +kernel)
def tenOneProof82 : LPProof 10 tenOneShape82 (shapeKnown 10 tenOneShape82) [] := tenOneBranch82_1
def tenOneShape83 : OmissionShape := [(1,1), (8,0)]
private def tenOneFix83_1 : List (ℕ × Bool) := []
private def tenOneCombo83_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (22, .score 1),
  (25, .score 2),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch83_1 : LPProof 10 tenOneShape83 (shapeKnown 10 tenOneShape83) tenOneFix83_1 := .leaf tenOneCombo83_1 (by decide +kernel)
def tenOneProof83 : LPProof 10 tenOneShape83 (shapeKnown 10 tenOneShape83) [] := tenOneBranch83_1

end UnionClosedBoundary.FiniteMask
