import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape28 : OmissionShape := [(1,0), (2,2), (4,1)]
private def tenOneFix28_1 : List (ℕ × Bool) := []
private def tenOneCombo28_1 : ShapeLPCombo 10 := [
  (51, .unit 0),
  (8, .union 25 992),
  (1, .union 25 993),
  (43, .union 30 992),
  (4, .score 0),
  (12, .score 3),
  (12, .score 4),
  (10, .score 5),
  (13, .score 9),
  (510, .known 1023),
  (336, .known 1022)
]
private def tenOneBranch28_1 : LPProof 10 tenOneShape28 (shapeKnown 10 tenOneShape28) tenOneFix28_1 := .leaf tenOneCombo28_1 (by decide +kernel)
def tenOneProof28 : LPProof 10 tenOneShape28 (shapeKnown 10 tenOneShape28) [] := tenOneBranch28_1
def tenOneShape29 : OmissionShape := [(1,0), (2,2), (5,0)]
private def tenOneFix29_1 : List (ℕ × Bool) := []
private def tenOneCombo29_1 : ShapeLPCombo 10 := [
  (51, .unit 0),
  (8, .union 25 992),
  (1, .union 25 993),
  (43, .union 30 992),
  (4, .score 0),
  (19, .score 3),
  (4, .score 4),
  (23, .score 5),
  (510, .known 1023),
  (336, .known 1022)
]
private def tenOneBranch29_1 : LPProof 10 tenOneShape29 (shapeKnown 10 tenOneShape29) tenOneFix29_1 := .leaf tenOneCombo29_1 (by decide +kernel)
def tenOneProof29 : LPProof 10 tenOneShape29 (shapeKnown 10 tenOneShape29) [] := tenOneBranch29_1
def tenOneShape30 : OmissionShape := [(1,0), (2,3), (3,1)]
private def tenOneFix30_1 : List (ℕ × Bool) := []
private def tenOneCombo30_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (38, .union 25 961),
  (38, .union 41 960),
  (38, .union 49 960),
  (1, .union 56 960),
  (7, .union 56 961),
  (4, .score 0),
  (8, .score 3),
  (8, .score 4),
  (8, .score 5),
  (3, .score 6),
  (14, .score 9),
  (454, .known 1023),
  (333, .known 1022)
]
private def tenOneBranch30_1 : LPProof 10 tenOneShape30 (shapeKnown 10 tenOneShape30) tenOneFix30_1 := .leaf tenOneCombo30_1 (by decide +kernel)
def tenOneProof30 : LPProof 10 tenOneShape30 (shapeKnown 10 tenOneShape30) [] := tenOneBranch30_1
def tenOneShape31 : OmissionShape := [(1,0), (2,3), (4,0)]
private def tenOneFix31_1 : List (ℕ × Bool) := []
private def tenOneCombo31_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (37, .union 25 960),
  (3, .union 41 960),
  (37, .union 41 961),
  (37, .union 49 960),
  (8, .union 56 961),
  (4, .score 0),
  (8, .score 3),
  (9, .score 4),
  (8, .score 5),
  (17, .score 6),
  (454, .known 1023),
  (333, .known 1022)
]
private def tenOneBranch31_1 : LPProof 10 tenOneShape31 (shapeKnown 10 tenOneShape31) tenOneFix31_1 := .leaf tenOneCombo31_1 (by decide +kernel)
def tenOneProof31 : LPProof 10 tenOneShape31 (shapeKnown 10 tenOneShape31) [] := tenOneBranch31_1

end UnionClosedBoundary.FiniteMask
