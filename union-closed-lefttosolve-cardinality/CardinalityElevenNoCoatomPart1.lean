import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape4 : OmissionShape := [(2,0), (2,0), (2,0), (4,1)]
private def elevenFix4_1 : List (ℕ × Bool) := []
private def elevenCombo4_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 4),
  (3, .score 10),
  (92, .known 2047)
]
private def elevenBranch4_1 : LPProof 11 elevenShape4 [2047] elevenFix4_1 := .leaf elevenCombo4_1 (by decide +kernel)
def elevenProof4 : LPProof 11 elevenShape4 [2047] [] := elevenBranch4_1
def elevenShape5 : OmissionShape := [(2,0), (2,0), (2,0), (5,0)]
private def elevenFix5_1 : List (ℕ × Bool) := []
private def elevenCombo5_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 4),
  (2, .score 6),
  (92, .known 2047)
]
private def elevenBranch5_1 : LPProof 11 elevenShape5 [2047] elevenFix5_1 := .leaf elevenCombo5_1 (by decide +kernel)
def elevenProof5 : LPProof 11 elevenShape5 [2047] [] := elevenBranch5_1
def elevenShape6 : OmissionShape := [(2,0), (2,0), (2,1), (2,2)]
private def elevenFix6_1 : List (ℕ × Bool) := []
private def elevenCombo6_1 : ShapeLPCombo 11 := [
  (2, .union 15 112),
  (17, .union 15 115),
  (31, .union 15 124),
  (44, .union 15 1920),
  (63, .union 112 515),
  (49, .union 112 1920),
  (43, .union 115 524),
  (19, .union 124 515),
  (33, .union 524 1027),
  (49, .union 1027 1136),
  (9, .score 0),
  (10, .score 2),
  (15, .score 6),
  (10, .score 9),
  (10, .score 10),
  (596, .known 2047)
]
private def elevenBranch6_1 : LPProof 11 elevenShape6 [2047] elevenFix6_1 := .leaf elevenCombo6_1 (by decide +kernel)
def elevenProof6 : LPProof 11 elevenShape6 [2047] [] := elevenBranch6_1
def elevenShape7 : OmissionShape := [(2,0), (2,0), (2,1), (3,1)]
private def elevenFix7_1 : List (ℕ × Bool) := []
private def elevenCombo7_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 6),
  (3, .score 10),
  (92, .known 2047)
]
private def elevenBranch7_1 : LPProof 11 elevenShape7 [2047] elevenFix7_1 := .leaf elevenCombo7_1 (by decide +kernel)
def elevenProof7 : LPProof 11 elevenShape7 [2047] [] := elevenBranch7_1

end UnionClosedBoundary.FiniteMask
