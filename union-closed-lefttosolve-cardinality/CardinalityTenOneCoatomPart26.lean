import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape104 : OmissionShape := [(1,3), (2,0), (3,1)]
private def tenOneFix104_1 : List (ℕ × Bool) := []
private def tenOneCombo104_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (38, .union 14 960),
  (4, .union 15 962),
  (39, .union 15 964),
  (42, .union 50 968),
  (7, .union 52 960),
  (35, .union 52 962),
  (42, .union 56 960),
  (3, .union 962 964),
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (10, .score 4),
  (11, .score 9),
  (377, .known 1023),
  (339, .known 1022)
]
private def tenOneBranch104_1 : LPProof 10 tenOneShape104 (shapeKnown 10 tenOneShape104) tenOneFix104_1 := .leaf tenOneCombo104_1 (by decide +kernel)
def tenOneProof104 : LPProof 10 tenOneShape104 (shapeKnown 10 tenOneShape104) [] := tenOneBranch104_1
def tenOneShape105 : OmissionShape := [(1,3), (2,0), (4,0)]
private def tenOneFix105_1 : List (ℕ × Bool) := []
private def tenOneCombo105_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (29, .union 14 960),
  (32, .union 15 960),
  (3, .union 50 960),
  (42, .union 50 964),
  (13, .union 52 960),
  (32, .union 52 968),
  (13, .union 56 960),
  (32, .union 56 962),
  (10, .union 962 968),
  (6, .score 1),
  (6, .score 2),
  (6, .score 3),
  (9, .score 4),
  (11, .score 6),
  (378, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch105_1 : LPProof 10 tenOneShape105 (shapeKnown 10 tenOneShape105) tenOneFix105_1 := .leaf tenOneCombo105_1 (by decide +kernel)
def tenOneProof105 : LPProof 10 tenOneShape105 (shapeKnown 10 tenOneShape105) [] := tenOneBranch105_1
def tenOneShape106 : OmissionShape := [(1,3), (2,1), (2,1)]
private def tenOneFix106_1 : List (ℕ × Bool) := []
private def tenOneCombo106_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (24, .union 14 112),
  (9, .union 14 114),
  (25, .union 15 114),
  (12, .union 15 904),
  (20, .union 112 898),
  (31, .union 112 900),
  (8, .union 114 904),
  (42, .union 116 896),
  (32, .union 120 896),
  (10, .union 120 904),
  (11, .union 898 900),
  (11, .union 898 904),
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (10, .score 6),
  (10, .score 9),
  (364, .known 1023),
  (327, .known 1022)
]
private def tenOneBranch106_1 : LPProof 10 tenOneShape106 (shapeKnown 10 tenOneShape106) tenOneFix106_1 := .leaf tenOneCombo106_1 (by decide +kernel)
def tenOneProof106 : LPProof 10 tenOneShape106 (shapeKnown 10 tenOneShape106) [] := tenOneBranch106_1
def tenOneShape107 : OmissionShape := [(1,3), (2,1), (3,0)]
private def tenOneFix107_1 : List (ℕ × Bool) := []
private def tenOneCombo107_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (11, .union 14 114),
  (28, .union 14 896),
  (44, .union 15 900),
  (19, .union 112 896),
  (46, .union 112 904),
  (22, .union 114 898),
  (25, .union 116 898),
  (5, .union 116 900),
  (3, .union 116 904),
  (31, .union 120 896),
  (2, .union 120 898),
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (1, .score 4),
  (11, .score 6),
  (10, .score 7),
  (364, .known 1023),
  (327, .known 1022)
]
private def tenOneBranch107_1 : LPProof 10 tenOneShape107 (shapeKnown 10 tenOneShape107) tenOneFix107_1 := .leaf tenOneCombo107_1 (by decide +kernel)
def tenOneProof107 : LPProof 10 tenOneShape107 (shapeKnown 10 tenOneShape107) [] := tenOneBranch107_1

end UnionClosedBoundary.FiniteMask
