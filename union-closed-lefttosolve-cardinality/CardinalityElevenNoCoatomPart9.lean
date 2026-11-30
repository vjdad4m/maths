import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape36 : OmissionShape := [(2,0), (3,0), (5,1)]
private def elevenFix36_1 : List (ℕ × Bool) := []
private def elevenCombo36_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch36_1 : LPProof 11 elevenShape36 [2047] elevenFix36_1 := .leaf elevenCombo36_1 (by decide +kernel)
def elevenProof36 : LPProof 11 elevenShape36 [2047] [] := elevenBranch36_1
def elevenShape37 : OmissionShape := [(2,0), (3,0), (6,0)]
private def elevenFix37_1 : List (ℕ × Bool) := []
private def elevenCombo37_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch37_1 : LPProof 11 elevenShape37 [2047] elevenFix37_1 := .leaf elevenCombo37_1 (by decide +kernel)
def elevenProof37 : LPProof 11 elevenShape37 [2047] [] := elevenBranch37_1
def elevenShape38 : OmissionShape := [(2,0), (3,1), (3,2)]
private def elevenFix38_1 : List (ℕ × Bool) := []
private def elevenCombo38_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (3, .score 5),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch38_1 : LPProof 11 elevenShape38 [2047] elevenFix38_1 := .leaf elevenCombo38_1 (by decide +kernel)
def elevenProof38 : LPProof 11 elevenShape38 [2047] [] := elevenBranch38_1
def elevenShape39 : OmissionShape := [(2,0), (3,1), (4,1)]
private def elevenFix39_1 : List (ℕ × Bool) := []
private def elevenCombo39_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 5),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch39_1 : LPProof 11 elevenShape39 [2047] elevenFix39_1 := .leaf elevenCombo39_1 (by decide +kernel)
def elevenProof39 : LPProof 11 elevenShape39 [2047] [] := elevenBranch39_1

end UnionClosedBoundary.FiniteMask
