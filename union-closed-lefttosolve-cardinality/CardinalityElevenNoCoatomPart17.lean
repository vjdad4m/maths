import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape68 : OmissionShape := [(2,1), (5,3)]
private def elevenFix68_1 : List (ℕ × Bool) := []
private def elevenCombo68_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 2),
  (2, .score 8),
  (1, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch68_1 : LPProof 11 elevenShape68 [2047] elevenFix68_1 := .leaf elevenCombo68_1 (by decide +kernel)
def elevenProof68 : LPProof 11 elevenShape68 [2047] [] := elevenBranch68_1
def elevenShape69 : OmissionShape := [(2,1), (6,2)]
private def elevenFix69_1 : List (ℕ × Bool) := []
private def elevenCombo69_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch69_1 : LPProof 11 elevenShape69 [2047] elevenFix69_1 := .leaf elevenCombo69_1 (by decide +kernel)
def elevenProof69 : LPProof 11 elevenShape69 [2047] [] := elevenBranch69_1
def elevenShape70 : OmissionShape := [(2,1), (7,1)]
private def elevenFix70_1 : List (ℕ × Bool) := []
private def elevenCombo70_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 3),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch70_1 : LPProof 11 elevenShape70 [2047] elevenFix70_1 := .leaf elevenCombo70_1 (by decide +kernel)
def elevenProof70 : LPProof 11 elevenShape70 [2047] [] := elevenBranch70_1
def elevenShape71 : OmissionShape := [(2,1), (8,0)]
private def elevenFix71_1 : List (ℕ × Bool) := []
private def elevenCombo71_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 3),
  (92, .known 2047)
]
private def elevenBranch71_1 : LPProof 11 elevenShape71 [2047] elevenFix71_1 := .leaf elevenCombo71_1 (by decide +kernel)
def elevenProof71 : LPProof 11 elevenShape71 [2047] [] := elevenBranch71_1

end UnionClosedBoundary.FiniteMask
