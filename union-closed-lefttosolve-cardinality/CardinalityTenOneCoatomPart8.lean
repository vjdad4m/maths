import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape32 : OmissionShape := [(1,0), (2,4), (3,0)]
private def tenOneFix32_1 : List (ℕ × Bool) := []
private def tenOneCombo32_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (42, .union 25 896),
  (10, .union 41 912),
  (32, .union 41 960),
  (42, .union 49 73),
  (16, .union 56 97),
  (13, .union 56 897),
  (28, .union 81 896),
  (10, .union 81 897),
  (4, .union 81 904),
  (25, .union 88 904),
  (4, .union 88 960),
  (25, .union 97 912),
  (29, .union 104 928),
  (29, .union 112 897),
  (7, .union 904 928),
  (4, .score 0),
  (5, .score 3),
  (5, .score 4),
  (5, .score 5),
  (5, .score 6),
  (10, .score 7),
  (358, .known 1023),
  (253, .known 1022)
]
private def tenOneBranch32_1 : LPProof 10 tenOneShape32 (shapeKnown 10 tenOneShape32) tenOneFix32_1 := .leaf tenOneCombo32_1 (by decide +kernel)
def tenOneProof32 : LPProof 10 tenOneShape32 (shapeKnown 10 tenOneShape32) [] := tenOneBranch32_1
def tenOneShape33 : OmissionShape := [(1,0), (3,0), (3,0), (3,0)]
private def tenOneFix33_1 : List (ℕ × Bool) := []
private def tenOneCombo33_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (66, .union 14 113),
  (7, .union 15 113),
  (61, .union 15 896),
  (11, .union 15 897),
  (61, .union 112 897),
  (1, .union 113 897),
  (12, .score 1),
  (13, .score 4),
  (13, .score 7),
  (377, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch33_1 : LPProof 10 tenOneShape33 (shapeKnown 10 tenOneShape33) tenOneFix33_1 := .leaf tenOneCombo33_1 (by decide +kernel)
def tenOneProof33 : LPProof 10 tenOneShape33 (shapeKnown 10 tenOneShape33) [] := tenOneBranch33_1
def tenOneShape34 : OmissionShape := [(1,0), (3,0), (3,3)]
private def tenOneFix34_1 : List (ℕ × Bool) := []
private def tenOneCombo34_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (40, .union 14 385),
  (25, .union 14 641),
  (13, .union 15 641),
  (38, .union 15 769),
  (2, .union 641 769),
  (3, .score 0),
  (16, .score 1),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (446, .known 1023),
  (348, .known 1022)
]
private def tenOneBranch34_1 : LPProof 10 tenOneShape34 (shapeKnown 10 tenOneShape34) tenOneFix34_1 := .leaf tenOneCombo34_1 (by decide +kernel)
def tenOneProof34 : LPProof 10 tenOneShape34 (shapeKnown 10 tenOneShape34) [] := tenOneBranch34_1
def tenOneShape35 : OmissionShape := [(1,0), (3,0), (4,2)]
private def tenOneFix35_1 : List (ℕ × Bool) := []
private def tenOneCombo35_1 : ShapeLPCombo 10 := [
  (47, .unit 0),
  (17, .union 14 1008),
  (9, .union 14 1009),
  (20, .union 15 769),
  (7, .union 15 1009),
  (23, .score 1),
  (21, .score 8),
  (3, .score 9),
  (450, .known 1023),
  (403, .known 1022)
]
private def tenOneBranch35_1 : LPProof 10 tenOneShape35 (shapeKnown 10 tenOneShape35) tenOneFix35_1 := .leaf tenOneCombo35_1 (by decide +kernel)
def tenOneProof35 : LPProof 10 tenOneShape35 (shapeKnown 10 tenOneShape35) [] := tenOneBranch35_1

end UnionClosedBoundary.FiniteMask
