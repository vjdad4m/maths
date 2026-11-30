import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape44 : OmissionShape := [(1,0), (4,0), (5,0)]
private def tenOneFix44_1 : List (ℕ × Bool) := []
private def tenOneCombo44_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 30 993),
  (24, .union 31 992),
  (24, .score 1),
  (24, .score 5),
  (429, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch44_1 : LPProof 10 tenOneShape44 (shapeKnown 10 tenOneShape44) tenOneFix44_1 := .leaf tenOneCombo44_1 (by decide +kernel)
def tenOneProof44 : LPProof 10 tenOneShape44 (shapeKnown 10 tenOneShape44) [] := tenOneBranch44_1
def tenOneShape45 : OmissionShape := [(1,0), (4,5)]
private def tenOneFix45_1 : List (ℕ × Bool) := []
private def tenOneCombo45_1 : ShapeLPCombo 10 := [
  (40, .unit 0),
  (17, .union 97 161),
  (23, .union 97 321),
  (23, .union 161 641),
  (34, .union 193 289),
  (6, .union 193 769),
  (6, .union 289 641),
  (6, .union 321 385),
  (11, .union 321 577),
  (11, .union 385 577),
  (11, .union 385 641),
  (11, .union 385 769),
  (17, .union 545 577),
  (23, .union 545 769),
  (2, .score 0),
  (8, .score 5),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (398, .known 1023),
  (323, .known 1022)
]
private def tenOneBranch45_1 : LPProof 10 tenOneShape45 (shapeKnown 10 tenOneShape45) tenOneFix45_1 := .leaf tenOneCombo45_1 (by decide +kernel)
def tenOneProof45 : LPProof 10 tenOneShape45 (shapeKnown 10 tenOneShape45) [] := tenOneBranch45_1
def tenOneShape46 : OmissionShape := [(1,0), (5,4)]
private def tenOneFix46_1 : List (ℕ × Bool) := []
private def tenOneCombo46_1 : ShapeLPCombo 10 := [
  (55, .unit 0),
  (8, .score 0),
  (12, .score 6),
  (12, .score 7),
  (12, .score 8),
  (12, .score 9),
  (547, .known 1023),
  (344, .known 1022)
]
private def tenOneBranch46_1 : LPProof 10 tenOneShape46 (shapeKnown 10 tenOneShape46) tenOneFix46_1 := .leaf tenOneCombo46_1 (by decide +kernel)
def tenOneProof46 : LPProof 10 tenOneShape46 (shapeKnown 10 tenOneShape46) [] := tenOneBranch46_1
def tenOneShape47 : OmissionShape := [(1,0), (6,3)]
private def tenOneFix47_1 : List (ℕ × Bool) := []
private def tenOneCombo47_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (7, .score 1),
  (14, .score 7),
  (14, .score 8),
  (14, .score 9),
  (476, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch47_1 : LPProof 10 tenOneShape47 (shapeKnown 10 tenOneShape47) tenOneFix47_1 := .leaf tenOneCombo47_1 (by decide +kernel)
def tenOneProof47 : LPProof 10 tenOneShape47 (shapeKnown 10 tenOneShape47) [] := tenOneBranch47_1

end UnionClosedBoundary.FiniteMask
