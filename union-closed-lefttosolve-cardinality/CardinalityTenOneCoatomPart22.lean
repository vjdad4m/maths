import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape88 : OmissionShape := [(1,2), (2,0), (4,1)]
private def tenOneFix88_1 : List (ℕ × Bool) := []
private def tenOneCombo88_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (2, .union 7 26),
  (40, .union 7 992),
  (31, .union 26 992),
  (33, .union 28 992),
  (9, .score 1),
  (9, .score 2),
  (11, .score 3),
  (14, .score 9),
  (426, .known 1023),
  (383, .known 1022)
]
private def tenOneBranch88_1 : LPProof 10 tenOneShape88 (shapeKnown 10 tenOneShape88) tenOneFix88_1 := .leaf tenOneCombo88_1 (by decide +kernel)
def tenOneProof88 : LPProof 10 tenOneShape88 (shapeKnown 10 tenOneShape88) [] := tenOneBranch88_1
def tenOneShape89 : OmissionShape := [(1,2), (2,0), (5,0)]
private def tenOneFix89_1 : List (ℕ × Bool) := []
private def tenOneCombo89_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (40, .union 7 992),
  (33, .union 26 992),
  (33, .union 28 992),
  (9, .score 1),
  (9, .score 2),
  (10, .score 3),
  (14, .score 5),
  (426, .known 1023),
  (383, .known 1022)
]
private def tenOneBranch89_1 : LPProof 10 tenOneShape89 (shapeKnown 10 tenOneShape89) tenOneFix89_1 := .leaf tenOneCombo89_1 (by decide +kernel)
def tenOneProof89 : LPProof 10 tenOneShape89 (shapeKnown 10 tenOneShape89) [] := tenOneBranch89_1
def tenOneShape90 : OmissionShape := [(1,2), (2,1), (2,2)]
private def tenOneFix90_1 : List (ℕ × Bool) := []
private def tenOneCombo90_1 : ShapeLPCombo 10 := [
  (39, .unit 0),
  (53, .union 7 56),
  (3, .union 56 770),
  (7, .union 56 772),
  (20, .union 56 960),
  (14, .union 58 60),
  (21, .union 58 960),
  (21, .union 60 960),
  (4, .union 262 770),
  (4, .union 312 518),
  (33, .union 312 568),
  (1, .union 312 960),
  (6, .union 568 960),
  (7, .score 1),
  (7, .score 2),
  (2, .score 3),
  (8, .score 5),
  (7, .score 8),
  (7, .score 9),
  (387, .known 1023),
  (348, .known 1022)
]
private def tenOneBranch90_1 : LPProof 10 tenOneShape90 (shapeKnown 10 tenOneShape90) tenOneFix90_1 := .leaf tenOneCombo90_1 (by decide +kernel)
def tenOneProof90 : LPProof 10 tenOneShape90 (shapeKnown 10 tenOneShape90) [] := tenOneBranch90_1
def tenOneShape91 : OmissionShape := [(1,2), (2,1), (3,1)]
private def tenOneFix91_1 : List (ℕ × Bool) := []
private def tenOneCombo91_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (39, .union 7 56),
  (3, .union 7 58),
  (3, .union 7 60),
  (23, .union 7 960),
  (42, .union 56 960),
  (34, .union 58 60),
  (7, .score 1),
  (7, .score 2),
  (2, .score 3),
  (10, .score 5),
  (4, .score 6),
  (11, .score 9),
  (408, .known 1023),
  (367, .known 1022)
]
private def tenOneBranch91_1 : LPProof 10 tenOneShape91 (shapeKnown 10 tenOneShape91) tenOneFix91_1 := .leaf tenOneCombo91_1 (by decide +kernel)
def tenOneProof91 : LPProof 10 tenOneShape91 (shapeKnown 10 tenOneShape91) [] := tenOneBranch91_1

end UnionClosedBoundary.FiniteMask
