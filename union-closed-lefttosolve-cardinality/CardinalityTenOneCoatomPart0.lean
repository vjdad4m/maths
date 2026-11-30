import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape0 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (2,1)]
private def tenOneFix0_1 : List (ℕ × Bool) := []
private def tenOneCombo0_1 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (26, .union 7 121),
  (8, .union 7 518),
  (19, .union 7 897),
  (16, .union 7 920),
  (19, .union 25 103),
  (2, .union 25 536),
  (17, .union 25 608),
  (10, .union 25 896),
  (1, .union 25 897),
  (9, .union 25 902),
  (16, .union 25 992),
  (37, .union 30 97),
  (8, .union 31 97),
  (10, .union 31 896),
  (4, .union 97 518),
  (14, .union 97 536),
  (11, .union 97 896),
  (37, .union 102 896),
  (43, .union 120 897),
  (2, .score 0),
  (8, .score 1),
  (7, .score 3),
  (7, .score 5),
  (10, .score 9),
  (348, .known 1023),
  (275, .known 1022)
]
private def tenOneBranch0_1 : LPProof 10 tenOneShape0 (shapeKnown 10 tenOneShape0) tenOneFix0_1 := .leaf tenOneCombo0_1 (by decide +kernel)
def tenOneProof0 : LPProof 10 tenOneShape0 (shapeKnown 10 tenOneShape0) [] := tenOneBranch0_1
def tenOneShape1 : OmissionShape := [(1,0), (2,0), (2,0), (2,0), (3,0)]
private def tenOneFix1_1 : List (ℕ × Bool) := []
private def tenOneCombo1_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (40, .union 7 120),
  (13, .union 7 897),
  (21, .union 7 992),
  (44, .union 25 102),
  (24, .union 25 896),
  (43, .union 30 897),
  (16, .union 31 97),
  (17, .union 97 896),
  (24, .union 97 902),
  (15, .union 97 920),
  (4, .union 102 897),
  (22, .union 103 896),
  (10, .union 121 896),
  (2, .union 121 897),
  (3, .score 0),
  (7, .score 1),
  (8, .score 3),
  (8, .score 5),
  (10, .score 7),
  (363, .known 1023),
  (271, .known 1022)
]
private def tenOneBranch1_1 : LPProof 10 tenOneShape1 (shapeKnown 10 tenOneShape1) tenOneFix1_1 := .leaf tenOneCombo1_1 (by decide +kernel)
def tenOneProof1 : LPProof 10 tenOneShape1 (shapeKnown 10 tenOneShape1) [] := tenOneBranch1_1
def tenOneShape2 : OmissionShape := [(1,0), (2,0), (2,0), (2,3)]
private def tenOneFix2_1 : List (ℕ × Bool) := []
private def tenOneCombo2_1 : ShapeLPCombo 10 := [
  (31, .unit 0),
  (3, .union 7 281),
  (23, .union 7 641),
  (23, .union 7 769),
  (16, .union 7 896),
  (9, .union 25 135),
  (3, .union 25 263),
  (40, .union 25 518),
  (12, .union 25 519),
  (24, .union 30 281),
  (7, .union 30 385),
  (16, .union 31 280),
  (40, .union 134 536),
  (23, .union 135 262),
  (17, .union 152 262),
  (17, .union 152 641),
  (5, .union 152 992),
  (21, .union 153 385),
  (3, .union 153 537),
  (7, .union 153 992),
  (28, .union 263 537),
  (7, .union 280 519),
  (17, .union 280 769),
  (3, .union 281 992),
  (12, .union 385 519),
  (2, .score 0),
  (7, .score 1),
  (7, .score 3),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (312, .known 1023),
  (248, .known 1022)
]
private def tenOneBranch2_1 : LPProof 10 tenOneShape2 (shapeKnown 10 tenOneShape2) tenOneFix2_1 := .leaf tenOneCombo2_1 (by decide +kernel)
def tenOneProof2 : LPProof 10 tenOneShape2 (shapeKnown 10 tenOneShape2) [] := tenOneBranch2_1
def tenOneShape3 : OmissionShape := [(1,0), (2,0), (2,0), (3,2)]
private def tenOneFix3_1 : List (ℕ × Bool) := []
private def tenOneCombo3_1 : ShapeLPCombo 10 := [
  (42, .unit 0),
  (27, .union 7 536),
  (10, .union 7 537),
  (3, .union 7 769),
  (34, .union 7 992),
  (28, .union 25 262),
  (37, .union 25 518),
  (10, .union 25 519),
  (29, .union 30 280),
  (6, .union 30 769),
  (1, .union 262 536),
  (8, .union 536 992),
  (3, .score 0),
  (10, .score 1),
  (10, .score 3),
  (10, .score 8),
  (9, .score 9),
  (415, .known 1023),
  (308, .known 1022)
]
private def tenOneBranch3_1 : LPProof 10 tenOneShape3 (shapeKnown 10 tenOneShape3) tenOneFix3_1 := .leaf tenOneCombo3_1 (by decide +kernel)
def tenOneProof3 : LPProof 10 tenOneShape3 (shapeKnown 10 tenOneShape3) [] := tenOneBranch3_1

end UnionClosedBoundary.FiniteMask
