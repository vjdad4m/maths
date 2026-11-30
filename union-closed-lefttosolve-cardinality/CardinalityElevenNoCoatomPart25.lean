import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape100 : OmissionShape := [(3,0), (4,4)]
private def elevenFix100_1 : List (ℕ × Bool) := []
private def elevenCombo100_1 : ShapeLPCombo 11 := [
  (3, .score 0),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch100_1 : LPProof 11 elevenShape100 [2047] elevenFix100_1 := .leaf elevenCombo100_1 (by decide +kernel)
def elevenProof100 : LPProof 11 elevenShape100 [2047] [] := elevenBranch100_1
def elevenShape101 : OmissionShape := [(3,0), (5,3)]
private def elevenFix101_1 : List (ℕ × Bool) := []
private def elevenCombo101_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (1, .score 8),
  (3, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch101_1 : LPProof 11 elevenShape101 [2047] elevenFix101_1 := .leaf elevenCombo101_1 (by decide +kernel)
def elevenProof101 : LPProof 11 elevenShape101 [2047] [] := elevenBranch101_1
def elevenShape102 : OmissionShape := [(3,0), (6,2)]
private def elevenFix102_1 : List (ℕ × Bool) := []
private def elevenCombo102_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (3, .score 3),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch102_1 : LPProof 11 elevenShape102 [2047] elevenFix102_1 := .leaf elevenCombo102_1 (by decide +kernel)
def elevenProof102 : LPProof 11 elevenShape102 [2047] [] := elevenBranch102_1
def elevenShape103 : OmissionShape := [(3,0), (7,1)]
private def elevenFix103_1 : List (ℕ × Bool) := []
private def elevenCombo103_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch103_1 : LPProof 11 elevenShape103 [2047] elevenFix103_1 := .leaf elevenCombo103_1 (by decide +kernel)
def elevenProof103 : LPProof 11 elevenShape103 [2047] [] := elevenBranch103_1

end UnionClosedBoundary.FiniteMask
