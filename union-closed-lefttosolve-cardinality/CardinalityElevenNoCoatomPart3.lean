import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape12 : OmissionShape := [(2,0), (2,0), (3,0), (4,0)]
private def elevenFix12_1 : List (ℕ × Bool) := []
private def elevenCombo12_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 4),
  (3, .score 7),
  (92, .known 2047)
]
private def elevenBranch12_1 : LPProof 11 elevenShape12 [2047] elevenFix12_1 := .leaf elevenCombo12_1 (by decide +kernel)
def elevenProof12 : LPProof 11 elevenShape12 [2047] [] := elevenBranch12_1
def elevenShape13 : OmissionShape := [(2,0), (2,0), (3,4)]
private def elevenFix13_1 : List (ℕ × Bool) := []
private def elevenFix13_2 : List (ℕ × Bool) := [(515,false)]
private def elevenCombo13_2 : ShapeLPCombo 11 := [
  (392, .unit 0),
  (218, .union 15 268),
  (174, .union 15 387),
  (338, .union 131 524),
  (178, .union 131 1548),
  (109, .union 131 1792),
  (348, .union 140 1539),
  (111, .union 140 1664),
  (36, .union 259 1155),
  (305, .union 259 1408),
  (281, .union 259 1664),
  (4, .union 259 1792),
  (214, .union 268 1283),
  (28, .union 268 1539),
  (40, .union 387 1027),
  (127, .union 524 1027),
  (133, .union 524 1792),
  (392, .union 643 1036),
  (178, .union 652 771),
  (214, .union 771 1792),
  (178, .union 780 1155),
  (459, .union 896 1027),
  (67, .union 1036 1664),
  (16, .union 1408 1539),
  (75, .score 0),
  (99, .score 2),
  (59, .score 7),
  (59, .score 8),
  (40, .score 9),
  (59, .score 10),
  (4309, .known 2047),
  (764, .fixed 515 false)
]
private def elevenBranch13_2 : LPProof 11 elevenShape13 [2047] elevenFix13_2 := .leaf elevenCombo13_2 (by decide +kernel)
private def elevenFix13_3 : List (ℕ × Bool) := [(515,true)]
private def elevenCombo13_3 : ShapeLPCombo 11 := [
  (14, .unit 0),
  (12, .union 15 515),
  (16, .union 131 515),
  (34, .union 140 515),
  (16, .union 259 515),
  (34, .union 268 515),
  (6, .union 387 515),
  (30, .union 396 515),
  (17, .union 515 524),
  (8, .union 515 652),
  (8, .union 515 780),
  (13, .union 515 896),
  (16, .union 515 1027),
  (34, .union 515 1036),
  (6, .union 515 1155),
  (30, .union 515 1164),
  (6, .union 515 1283),
  (30, .union 515 1292),
  (30, .union 515 1408),
  (21, .union 515 1420),
  (8, .union 515 1548),
  (13, .union 515 1664),
  (13, .union 515 1792),
  (3, .union 515 1920),
  (5, .score 0),
  (2, .score 2),
  (1, .score 7),
  (1, .score 8),
  (4, .score 9),
  (1, .score 10),
  (159, .known 2047),
  (407, .fixed 515 true)
]
private def elevenBranch13_3 : LPProof 11 elevenShape13 [2047] elevenFix13_3 := .leaf elevenCombo13_3 (by decide +kernel)
private def elevenBranch13_1 : LPProof 11 elevenShape13 [2047] elevenFix13_1 := .split 515 elevenBranch13_2 elevenBranch13_3
def elevenProof13 : LPProof 11 elevenShape13 [2047] [] := elevenBranch13_1
def elevenShape14 : OmissionShape := [(2,0), (2,0), (4,3)]
private def elevenFix14_1 : List (ℕ × Bool) := []
private def elevenCombo14_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 8),
  (2, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch14_1 : LPProof 11 elevenShape14 [2047] elevenFix14_1 := .leaf elevenCombo14_1 (by decide +kernel)
def elevenProof14 : LPProof 11 elevenShape14 [2047] [] := elevenBranch14_1
def elevenShape15 : OmissionShape := [(2,0), (2,0), (5,2)]
private def elevenFix15_1 : List (ℕ × Bool) := []
private def elevenCombo15_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (3, .score 2),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch15_1 : LPProof 11 elevenShape15 [2047] elevenFix15_1 := .leaf elevenCombo15_1 (by decide +kernel)
def elevenProof15 : LPProof 11 elevenShape15 [2047] [] := elevenBranch15_1

end UnionClosedBoundary.FiniteMask
