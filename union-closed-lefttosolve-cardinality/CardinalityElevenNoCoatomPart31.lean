import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape124 : OmissionShape := [(4,2), (5,0)]
private def elevenFix124_1 : List (ℕ × Bool) := []
private def elevenCombo124_1 : ShapeLPCombo 11 := [
  (3, .score 0),
  (1, .score 4),
  (1, .score 5),
  (4, .score 6),
  (92, .known 2047)
]
private def elevenBranch124_1 : LPProof 11 elevenShape124 [2047] elevenFix124_1 := .leaf elevenCombo124_1 (by decide +kernel)
def elevenProof124 : LPProof 11 elevenShape124 [2047] [] := elevenBranch124_1
def elevenShape125 : OmissionShape := [(5,0), (5,1)]
private def elevenFix125_1 : List (ℕ × Bool) := []
private def elevenCombo125_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch125_1 : LPProof 11 elevenShape125 [2047] elevenFix125_1 := .leaf elevenCombo125_1 (by decide +kernel)
def elevenProof125 : LPProof 11 elevenShape125 [2047] [] := elevenBranch125_1
def elevenShape126 : OmissionShape := [(5,0), (6,0)]
private def elevenFix126_1 : List (ℕ × Bool) := []
private def elevenCombo126_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch126_1 : LPProof 11 elevenShape126 [2047] elevenFix126_1 := .leaf elevenCombo126_1 (by decide +kernel)
def elevenProof126 : LPProof 11 elevenShape126 [2047] [] := elevenBranch126_1

end UnionClosedBoundary.FiniteMask
