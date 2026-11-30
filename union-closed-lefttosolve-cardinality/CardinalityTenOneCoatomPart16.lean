import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape64 : OmissionShape := [(1,1), (2,1), (3,2)]
private def tenOneFix64_1 : List (ℕ × Bool) := []
private def tenOneCombo64_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (5, .union 19 992),
  (14, .union 28 259),
  (38, .union 28 515),
  (19, .union 28 992),
  (24, .union 259 992),
  (10, .score 1),
  (14, .score 4),
  (10, .score 8),
  (10, .score 9),
  (429, .known 1023),
  (386, .known 1022)
]
private def tenOneBranch64_1 : LPProof 10 tenOneShape64 (shapeKnown 10 tenOneShape64) tenOneFix64_1 := .leaf tenOneCombo64_1 (by decide +kernel)
def tenOneProof64 : LPProof 10 tenOneShape64 (shapeKnown 10 tenOneShape64) [] := tenOneBranch64_1
def tenOneShape65 : OmissionShape := [(1,1), (2,1), (4,1)]
private def tenOneFix65_1 : List (ℕ × Bool) := []
private def tenOneCombo65_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (5, .union 19 992),
  (45, .union 28 992),
  (6, .score 1),
  (19, .score 4),
  (20, .score 9),
  (452, .known 1023),
  (407, .known 1022)
]
private def tenOneBranch65_1 : LPProof 10 tenOneShape65 (shapeKnown 10 tenOneShape65) tenOneFix65_1 := .leaf tenOneCombo65_1 (by decide +kernel)
def tenOneProof65 : LPProof 10 tenOneShape65 (shapeKnown 10 tenOneShape65) [] := tenOneBranch65_1
def tenOneShape66 : OmissionShape := [(1,1), (2,1), (5,0)]
private def tenOneFix66_1 : List (ℕ × Bool) := []
private def tenOneCombo66_1 : ShapeLPCombo 10 := [
  (46, .unit 0),
  (8, .union 19 992),
  (35, .union 28 992),
  (4, .union 30 992),
  (4, .score 1),
  (21, .score 4),
  (21, .score 5),
  (456, .known 1023),
  (407, .known 1022)
]
private def tenOneBranch66_1 : LPProof 10 tenOneShape66 (shapeKnown 10 tenOneShape66) tenOneFix66_1 := .leaf tenOneCombo66_1 (by decide +kernel)
def tenOneProof66 : LPProof 10 tenOneShape66 (shapeKnown 10 tenOneShape66) [] := tenOneBranch66_1
def tenOneShape67 : OmissionShape := [(1,1), (2,2), (2,2)]
private def tenOneFix67_1 : List (ℕ × Bool) := []
private def tenOneCombo67_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (17, .union 19 515),
  (23, .union 19 960),
  (41, .union 35 60),
  (23, .union 60 960),
  (23, .union 259 515),
  (17, .union 259 960),
  (10, .score 1),
  (8, .score 4),
  (8, .score 5),
  (8, .score 8),
  (8, .score 9),
  (407, .known 1023),
  (366, .known 1022)
]
private def tenOneBranch67_1 : LPProof 10 tenOneShape67 (shapeKnown 10 tenOneShape67) tenOneFix67_1 := .leaf tenOneCombo67_1 (by decide +kernel)
def tenOneProof67 : LPProof 10 tenOneShape67 (shapeKnown 10 tenOneShape67) [] := tenOneBranch67_1

end UnionClosedBoundary.FiniteMask
