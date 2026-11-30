import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape24 : OmissionShape := [(1,0), (2,1), (5,1)]
private def tenOneFix24_1 : List (ℕ × Bool) := []
private def tenOneCombo24_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 14 1008),
  (24, .union 15 1009),
  (20, .score 1),
  (3, .score 3),
  (24, .score 9),
  (452, .known 1023),
  (405, .known 1022)
]
private def tenOneBranch24_1 : LPProof 10 tenOneShape24 (shapeKnown 10 tenOneShape24) tenOneFix24_1 := .leaf tenOneCombo24_1 (by decide +kernel)
def tenOneProof24 : LPProof 10 tenOneShape24 (shapeKnown 10 tenOneShape24) [] := tenOneBranch24_1
def tenOneShape25 : OmissionShape := [(1,0), (2,1), (6,0)]
private def tenOneFix25_1 : List (ℕ × Bool) := []
private def tenOneCombo25_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 14 1008),
  (24, .union 15 1009),
  (22, .score 1),
  (2, .score 3),
  (24, .score 4),
  (452, .known 1023),
  (405, .known 1022)
]
private def tenOneBranch25_1 : LPProof 10 tenOneShape25 (shapeKnown 10 tenOneShape25) tenOneFix25_1 := .leaf tenOneCombo25_1 (by decide +kernel)
def tenOneProof25 : LPProof 10 tenOneShape25 (shapeKnown 10 tenOneShape25) [] := tenOneBranch25_1
def tenOneShape26 : OmissionShape := [(1,0), (2,2), (2,3)]
private def tenOneFix26_1 : List (ℕ × Bool) := []
private def tenOneCombo26_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (9, .union 25 385),
  (21, .union 25 529),
  (28, .union 30 265),
  (19, .union 30 521),
  (23, .union 31 145),
  (4, .union 31 265),
  (10, .union 31 641),
  (31, .union 137 769),
  (7, .union 137 896),
  (15, .union 145 641),
  (5, .union 265 521),
  (19, .union 273 385),
  (19, .union 273 641),
  (16, .union 385 529),
  (14, .union 521 769),
  (1, .score 0),
  (8, .score 3),
  (8, .score 4),
  (7, .score 7),
  (7, .score 8),
  (7, .score 9),
  (375, .known 1023),
  (310, .known 1022)
]
private def tenOneBranch26_1 : LPProof 10 tenOneShape26 (shapeKnown 10 tenOneShape26) tenOneFix26_1 := .leaf tenOneCombo26_1 (by decide +kernel)
def tenOneProof26 : LPProof 10 tenOneShape26 (shapeKnown 10 tenOneShape26) [] := tenOneBranch26_1
def tenOneShape27 : OmissionShape := [(1,0), (2,2), (3,2)]
private def tenOneFix27_1 : List (ℕ × Bool) := []
private def tenOneCombo27_1 : ShapeLPCombo 10 := [
  (54, .unit 0),
  (2, .union 25 992),
  (62, .union 30 992),
  (2, .union 273 992),
  (2, .union 529 992),
  (7, .score 0),
  (12, .score 3),
  (11, .score 4),
  (12, .score 8),
  (12, .score 9),
  (542, .known 1023),
  (283, .known 1022)
]
private def tenOneBranch27_1 : LPProof 10 tenOneShape27 (shapeKnown 10 tenOneShape27) tenOneFix27_1 := .leaf tenOneCombo27_1 (by decide +kernel)
def tenOneProof27 : LPProof 10 tenOneShape27 (shapeKnown 10 tenOneShape27) [] := tenOneBranch27_1

end UnionClosedBoundary.FiniteMask
