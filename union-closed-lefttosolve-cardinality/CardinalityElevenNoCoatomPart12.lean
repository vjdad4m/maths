import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape48 : OmissionShape := [(2,0), (7,2)]
private def elevenFix48_1 : List (ℕ × Bool) := []
private def elevenCombo48_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (3, .score 2),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch48_1 : LPProof 11 elevenShape48 [2047] elevenFix48_1 := .leaf elevenCombo48_1 (by decide +kernel)
def elevenProof48 : LPProof 11 elevenShape48 [2047] [] := elevenBranch48_1
def elevenShape49 : OmissionShape := [(2,0), (8,1)]
private def elevenFix49_1 : List (ℕ × Bool) := []
private def elevenCombo49_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch49_1 : LPProof 11 elevenShape49 [2047] elevenFix49_1 := .leaf elevenCombo49_1 (by decide +kernel)
def elevenProof49 : LPProof 11 elevenShape49 [2047] [] := elevenBranch49_1
def elevenShape50 : OmissionShape := [(2,0), (9,0)]
private def elevenFix50_1 : List (ℕ × Bool) := []
private def elevenCombo50_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 2),
  (92, .known 2047)
]
private def elevenBranch50_1 : LPProof 11 elevenShape50 [2047] elevenFix50_1 := .leaf elevenCombo50_1 (by decide +kernel)
def elevenProof50 : LPProof 11 elevenShape50 [2047] [] := elevenBranch50_1
def elevenShape51 : OmissionShape := [(2,1), (2,1), (2,3)]
private def elevenFix51_1 : List (ℕ × Bool) := []
private def elevenCombo51_1 : ShapeLPCombo 11 := [
  (45, .union 7 568),
  (65, .union 7 1080),
  (55, .union 56 263),
  (56, .union 56 519),
  (6, .union 263 1792),
  (2, .union 312 1031),
  (60, .union 312 1984),
  (6, .union 519 1031),
  (16, .union 568 1031),
  (41, .union 1031 1792),
  (15, .score 2),
  (15, .score 5),
  (8, .score 8),
  (8, .score 9),
  (8, .score 10),
  (593, .known 2047)
]
private def elevenBranch51_1 : LPProof 11 elevenShape51 [2047] elevenFix51_1 := .leaf elevenCombo51_1 (by decide +kernel)
def elevenProof51 : LPProof 11 elevenShape51 [2047] [] := elevenBranch51_1

end UnionClosedBoundary.FiniteMask
