import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape104 : OmissionShape := [(3,0), (8,0)]
private def elevenFix104_1 : List (ℕ × Bool) := []
private def elevenCombo104_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 3),
  (92, .known 2047)
]
private def elevenBranch104_1 : LPProof 11 elevenShape104 [2047] elevenFix104_1 := .leaf elevenCombo104_1 (by decide +kernel)
def elevenProof104 : LPProof 11 elevenShape104 [2047] [] := elevenBranch104_1
def elevenShape105 : OmissionShape := [(3,1), (3,4)]
private def elevenFix105_1 : List (ℕ × Bool) := []
private def elevenCombo105_1 : ShapeLPCombo 11 := [
  (3, .score 3),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch105_1 : LPProof 11 elevenShape105 [2047] elevenFix105_1 := .leaf elevenCombo105_1 (by decide +kernel)
def elevenProof105 : LPProof 11 elevenShape105 [2047] [] := elevenBranch105_1
def elevenShape106 : OmissionShape := [(3,1), (4,3)]
private def elevenFix106_1 : List (ℕ × Bool) := []
private def elevenCombo106_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 3),
  (2, .score 8),
  (1, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch106_1 : LPProof 11 elevenShape106 [2047] elevenFix106_1 := .leaf elevenCombo106_1 (by decide +kernel)
def elevenProof106 : LPProof 11 elevenShape106 [2047] [] := elevenBranch106_1
def elevenShape107 : OmissionShape := [(3,1), (5,2)]
private def elevenFix107_1 : List (ℕ × Bool) := []
private def elevenCombo107_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch107_1 : LPProof 11 elevenShape107 [2047] elevenFix107_1 := .leaf elevenCombo107_1 (by decide +kernel)
def elevenProof107 : LPProof 11 elevenShape107 [2047] [] := elevenBranch107_1

end UnionClosedBoundary.FiniteMask
