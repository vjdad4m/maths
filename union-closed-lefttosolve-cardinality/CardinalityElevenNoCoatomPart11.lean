import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape44 : OmissionShape := [(2,0), (4,0), (5,0)]
private def elevenFix44_1 : List (ℕ × Bool) := []
private def elevenCombo44_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 2),
  (4, .score 6),
  (92, .known 2047)
]
private def elevenBranch44_1 : LPProof 11 elevenShape44 [2047] elevenFix44_1 := .leaf elevenCombo44_1 (by decide +kernel)
def elevenProof44 : LPProof 11 elevenShape44 [2047] [] := elevenBranch44_1
def elevenShape45 : OmissionShape := [(2,0), (4,5)]
private def elevenFix45_1 : List (ℕ × Bool) := []
private def elevenCombo45_1 : ShapeLPCombo 11 := [
  (23, .union 67 832),
  (5, .union 67 1600),
  (33, .union 67 1792),
  (47, .union 131 896),
  (14, .union 131 1664),
  (47, .union 259 1216),
  (14, .union 259 1792),
  (18, .union 448 704),
  (29, .union 448 1027),
  (29, .union 515 704),
  (25, .union 515 832),
  (7, .union 515 1664),
  (5, .union 1027 1408),
  (26, .union 1027 1664),
  (42, .union 1408 1600),
  (14, .score 0),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (8, .score 10),
  (583, .known 2047)
]
private def elevenBranch45_1 : LPProof 11 elevenShape45 [2047] elevenFix45_1 := .leaf elevenCombo45_1 (by decide +kernel)
def elevenProof45 : LPProof 11 elevenShape45 [2047] [] := elevenBranch45_1
def elevenShape46 : OmissionShape := [(2,0), (5,4)]
private def elevenFix46_1 : List (ℕ × Bool) := []
private def elevenCombo46_1 : ShapeLPCombo 11 := [
  (3, .score 0),
  (2, .score 7),
  (2, .score 8),
  (2, .score 9),
  (92, .known 2047)
]
private def elevenBranch46_1 : LPProof 11 elevenShape46 [2047] elevenFix46_1 := .leaf elevenCombo46_1 (by decide +kernel)
def elevenProof46 : LPProof 11 elevenShape46 [2047] [] := elevenBranch46_1
def elevenShape47 : OmissionShape := [(2,0), (6,3)]
private def elevenFix47_1 : List (ℕ × Bool) := []
private def elevenCombo47_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (1, .score 8),
  (2, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch47_1 : LPProof 11 elevenShape47 [2047] elevenFix47_1 := .leaf elevenCombo47_1 (by decide +kernel)
def elevenProof47 : LPProof 11 elevenShape47 [2047] [] := elevenBranch47_1

end UnionClosedBoundary.FiniteMask
