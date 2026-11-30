import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape100 : OmissionShape := [(1,2), (6,1)]
private def tenOneFix100_1 : List (ℕ × Bool) := []
private def tenOneCombo100_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 7 1016),
  (22, .score 1),
  (1, .score 2),
  (20, .score 3),
  (3, .score 9),
  (452, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch100_1 : LPProof 10 tenOneShape100 (shapeKnown 10 tenOneShape100) tenOneFix100_1 := .leaf tenOneCombo100_1 (by decide +kernel)
def tenOneProof100 : LPProof 10 tenOneShape100 (shapeKnown 10 tenOneShape100) [] := tenOneBranch100_1
def tenOneShape101 : OmissionShape := [(1,2), (7,0)]
private def tenOneFix101_1 : List (ℕ × Bool) := []
private def tenOneCombo101_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 7 1016),
  (22, .score 1),
  (1, .score 2),
  (24, .score 3),
  (452, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch101_1 : LPProof 10 tenOneShape101 (shapeKnown 10 tenOneShape101) tenOneFix101_1 := .leaf tenOneCombo101_1 (by decide +kernel)
def tenOneProof101 : LPProof 10 tenOneShape101 (shapeKnown 10 tenOneShape101) [] := tenOneBranch101_1
def tenOneShape102 : OmissionShape := [(1,3), (2,0), (2,0), (2,0)]
private def tenOneFix102_1 : List (ℕ × Bool) := []
private def tenOneCombo102_1 : ShapeLPCombo 10 := [
  (28, .unit 0),
  (9, .union 14 52),
  (8, .union 14 202),
  (23, .union 14 960),
  (13, .union 15 52),
  (8, .union 15 198),
  (5, .union 15 200),
  (21, .union 15 240),
  (17, .union 50 202),
  (25, .union 50 776),
  (4, .union 50 778),
  (3, .union 52 200),
  (21, .union 52 770),
  (25, .union 54 772),
  (4, .union 56 194),
  (25, .union 56 774),
  (8, .union 56 780),
  (10, .union 56 960),
  (25, .union 58 194),
  (25, .union 60 196),
  (17, .union 194 780),
  (21, .union 196 776),
  (17, .union 198 772),
  (6, .union 200 770),
  (33, .union 200 816),
  (8, .union 204 770),
  (18, .union 204 778),
  (12, .union 240 770),
  (4, .union 772 778),
  (3, .score 1),
  (3, .score 2),
  (3, .score 3),
  (6, .score 4),
  (6, .score 6),
  (6, .score 8),
  (278, .known 1023),
  (250, .known 1022)
]
private def tenOneBranch102_1 : LPProof 10 tenOneShape102 (shapeKnown 10 tenOneShape102) tenOneFix102_1 := .leaf tenOneCombo102_1 (by decide +kernel)
def tenOneProof102 : LPProof 10 tenOneShape102 (shapeKnown 10 tenOneShape102) [] := tenOneBranch102_1
def tenOneShape103 : OmissionShape := [(1,3), (2,0), (2,2)]
private def tenOneFix103_1 : List (ℕ × Bool) := []
private def tenOneCombo103_1 : ShapeLPCombo 10 := [
  (32, .unit 0),
  (11, .union 14 56),
  (1, .union 14 266),
  (15, .union 14 304),
  (1, .union 14 522),
  (19, .union 14 960),
  (2, .union 14 962),
  (2, .union 14 968),
  (16, .union 15 52),
  (15, .union 15 304),
  (30, .union 15 560),
  (29, .union 50 524),
  (7, .union 50 772),
  (14, .union 50 960),
  (2, .union 50 964),
  (1, .union 52 262),
  (6, .union 52 268),
  (29, .union 52 518),
  (28, .union 54 266),
  (8, .union 56 268),
  (27, .union 56 522),
  (5, .union 56 960),
  (14, .union 58 268),
  (7, .union 58 770),
  (7, .union 58 776),
  (28, .union 60 262),
  (4, .score 1),
  (4, .score 2),
  (4, .score 3),
  (7, .score 4),
  (7, .score 8),
  (7, .score 9),
  (323, .known 1023),
  (290, .known 1022)
]
private def tenOneBranch103_1 : LPProof 10 tenOneShape103 (shapeKnown 10 tenOneShape103) tenOneFix103_1 := .leaf tenOneCombo103_1 (by decide +kernel)
def tenOneProof103 : LPProof 10 tenOneShape103 (shapeKnown 10 tenOneShape103) [] := tenOneBranch103_1

end UnionClosedBoundary.FiniteMask
