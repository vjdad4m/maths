import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape4 : OmissionShape := [(1,0), (2,0), (2,0), (4,1)]
private def tenOneFix4_1 : List (ℕ × Bool) := []
private def tenOneCombo4_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (37, .union 7 30),
  (26, .union 7 992),
  (59, .union 25 992),
  (5, .union 25 993),
  (7, .score 0),
  (11, .score 1),
  (11, .score 3),
  (2, .score 5),
  (16, .score 9),
  (479, .known 1023),
  (297, .known 1022)
]
private def tenOneBranch4_1 : LPProof 10 tenOneShape4 (shapeKnown 10 tenOneShape4) tenOneFix4_1 := .leaf tenOneCombo4_1 (by decide +kernel)
def tenOneProof4 : LPProof 10 tenOneShape4 (shapeKnown 10 tenOneShape4) [] := tenOneBranch4_1
def tenOneShape5 : OmissionShape := [(1,0), (2,0), (2,0), (5,0)]
private def tenOneFix5_1 : List (ℕ × Bool) := []
private def tenOneCombo5_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (37, .union 7 30),
  (50, .union 7 992),
  (5, .union 7 993),
  (35, .union 25 992),
  (7, .score 0),
  (7, .score 1),
  (15, .score 3),
  (18, .score 5),
  (479, .known 1023),
  (297, .known 1022)
]
private def tenOneBranch5_1 : LPProof 10 tenOneShape5 (shapeKnown 10 tenOneShape5) tenOneFix5_1 := .leaf tenOneCombo5_1 (by decide +kernel)
def tenOneProof5 : LPProof 10 tenOneShape5 (shapeKnown 10 tenOneShape5) [] := tenOneBranch5_1
def tenOneShape6 : OmissionShape := [(1,0), (2,0), (2,1), (2,2)]
private def tenOneFix6_1 : List (ℕ × Bool) := []
private def tenOneCombo6_1 : ShapeLPCombo 10 := [
  (37, .unit 0),
  (8, .union 7 57),
  (1, .union 7 289),
  (30, .union 7 769),
  (13, .union 7 960),
  (37, .union 7 961),
  (7, .union 38 519),
  (16, .union 56 518),
  (30, .union 56 519),
  (15, .union 56 960),
  (24, .union 57 262),
  (37, .union 57 263),
  (1, .union 57 545),
  (11, .union 262 518),
  (8, .union 518 960),
  (8, .score 1),
  (12, .score 5),
  (8, .score 8),
  (8, .score 9),
  (366, .known 1023),
  (322, .known 1022)
]
private def tenOneBranch6_1 : LPProof 10 tenOneShape6 (shapeKnown 10 tenOneShape6) tenOneFix6_1 := .leaf tenOneCombo6_1 (by decide +kernel)
def tenOneProof6 : LPProof 10 tenOneShape6 (shapeKnown 10 tenOneShape6) [] := tenOneBranch6_1
def tenOneShape7 : OmissionShape := [(1,0), (2,0), (2,1), (3,1)]
private def tenOneFix7_1 : List (ℕ × Bool) := []
private def tenOneCombo7_1 : ShapeLPCombo 10 := [
  (42, .unit 0),
  (8, .union 7 38),
  (39, .union 7 56),
  (7, .union 7 518),
  (23, .union 7 960),
  (27, .union 7 961),
  (15, .union 56 961),
  (40, .union 57 960),
  (3, .score 0),
  (7, .score 1),
  (16, .score 5),
  (17, .score 9),
  (425, .known 1023),
  (331, .known 1022)
]
private def tenOneBranch7_1 : LPProof 10 tenOneShape7 (shapeKnown 10 tenOneShape7) tenOneFix7_1 := .leaf tenOneCombo7_1 (by decide +kernel)
def tenOneProof7 : LPProof 10 tenOneShape7 (shapeKnown 10 tenOneShape7) [] := tenOneBranch7_1

end UnionClosedBoundary.FiniteMask
