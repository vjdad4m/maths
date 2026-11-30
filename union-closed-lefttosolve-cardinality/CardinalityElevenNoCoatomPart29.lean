import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape116 : OmissionShape := [(3,4), (4,0)]
private def elevenFix116_1 : List (ℕ × Bool) := []
private def elevenCombo116_1 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (3, .score 7),
  (92, .known 2047)
]
private def elevenBranch116_1 : LPProof 11 elevenShape116 [2047] elevenFix116_1 := .leaf elevenCombo116_1 (by decide +kernel)
def elevenProof116 : LPProof 11 elevenShape116 [2047] [] := elevenBranch116_1
def elevenShape117 : OmissionShape := [(4,0), (4,3)]
private def elevenFix117_1 : List (ℕ × Bool) := []
private def elevenCombo117_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (1, .score 8),
  (3, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch117_1 : LPProof 11 elevenShape117 [2047] elevenFix117_1 := .leaf elevenCombo117_1 (by decide +kernel)
def elevenProof117 : LPProof 11 elevenShape117 [2047] [] := elevenBranch117_1
def elevenShape118 : OmissionShape := [(4,0), (5,2)]
private def elevenFix118_1 : List (ℕ × Bool) := []
private def elevenCombo118_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (3, .score 4),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch118_1 : LPProof 11 elevenShape118 [2047] elevenFix118_1 := .leaf elevenCombo118_1 (by decide +kernel)
def elevenProof118 : LPProof 11 elevenShape118 [2047] [] := elevenBranch118_1
def elevenShape119 : OmissionShape := [(4,0), (6,1)]
private def elevenFix119_1 : List (ℕ × Bool) := []
private def elevenCombo119_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch119_1 : LPProof 11 elevenShape119 [2047] elevenFix119_1 := .leaf elevenCombo119_1 (by decide +kernel)
def elevenProof119 : LPProof 11 elevenShape119 [2047] [] := elevenBranch119_1

end UnionClosedBoundary.FiniteMask
