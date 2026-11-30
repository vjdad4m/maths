import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape60 : OmissionShape := [(2,1), (3,0), (3,2)]
private def elevenFix60_1 : List (ℕ × Bool) := []
private def elevenCombo60_1 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 3),
  (2, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch60_1 : LPProof 11 elevenShape60 [2047] elevenFix60_1 := .leaf elevenCombo60_1 (by decide +kernel)
def elevenProof60 : LPProof 11 elevenShape60 [2047] [] := elevenBranch60_1
def elevenShape61 : OmissionShape := [(2,1), (3,0), (4,1)]
private def elevenFix61_1 : List (ℕ × Bool) := []
private def elevenCombo61_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (1, .score 3),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch61_1 : LPProof 11 elevenShape61 [2047] elevenFix61_1 := .leaf elevenCombo61_1 (by decide +kernel)
def elevenProof61 : LPProof 11 elevenShape61 [2047] [] := elevenBranch61_1
def elevenShape62 : OmissionShape := [(2,1), (3,0), (5,0)]
private def elevenFix62_1 : List (ℕ × Bool) := []
private def elevenCombo62_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (1, .score 3),
  (4, .score 6),
  (92, .known 2047)
]
private def elevenBranch62_1 : LPProof 11 elevenShape62 [2047] elevenFix62_1 := .leaf elevenCombo62_1 (by decide +kernel)
def elevenProof62 : LPProof 11 elevenShape62 [2047] [] := elevenBranch62_1
def elevenShape63 : OmissionShape := [(2,1), (3,1), (3,1)]
private def elevenFix63_1 : List (ℕ × Bool) := []
private def elevenCombo63_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (4, .score 6),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch63_1 : LPProof 11 elevenShape63 [2047] elevenFix63_1 := .leaf elevenCombo63_1 (by decide +kernel)
def elevenProof63 : LPProof 11 elevenShape63 [2047] [] := elevenBranch63_1

end UnionClosedBoundary.FiniteMask
