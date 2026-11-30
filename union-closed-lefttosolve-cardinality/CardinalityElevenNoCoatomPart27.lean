import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape108 : OmissionShape := [(3,1), (6,1)]
private def elevenFix108_1 : List (ℕ × Bool) := []
private def elevenCombo108_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 4),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch108_1 : LPProof 11 elevenShape108 [2047] elevenFix108_1 := .leaf elevenCombo108_1 (by decide +kernel)
def elevenProof108 : LPProof 11 elevenShape108 [2047] [] := elevenBranch108_1
def elevenShape109 : OmissionShape := [(3,1), (7,0)]
private def elevenFix109_1 : List (ℕ × Bool) := []
private def elevenCombo109_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 4),
  (92, .known 2047)
]
private def elevenBranch109_1 : LPProof 11 elevenShape109 [2047] elevenFix109_1 := .leaf elevenCombo109_1 (by decide +kernel)
def elevenProof109 : LPProof 11 elevenShape109 [2047] [] := elevenBranch109_1
def elevenShape110 : OmissionShape := [(3,2), (3,3)]
private def elevenFix110_1 : List (ℕ × Bool) := []
private def elevenCombo110_1 : ShapeLPCombo 11 := [
  (2, .score 3),
  (2, .score 4),
  (2, .score 8),
  (2, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch110_1 : LPProof 11 elevenShape110 [2047] elevenFix110_1 := .leaf elevenCombo110_1 (by decide +kernel)
def elevenProof110 : LPProof 11 elevenShape110 [2047] [] := elevenBranch110_1
def elevenShape111 : OmissionShape := [(3,2), (4,2)]
private def elevenFix111_1 : List (ℕ × Bool) := []
private def elevenCombo111_1 : ShapeLPCombo 11 := [
  (4, .score 3),
  (4, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch111_1 : LPProof 11 elevenShape111 [2047] elevenFix111_1 := .leaf elevenCombo111_1 (by decide +kernel)
def elevenProof111 : LPProof 11 elevenShape111 [2047] [] := elevenBranch111_1

end UnionClosedBoundary.FiniteMask
