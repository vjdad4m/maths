import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape16 : OmissionShape := [(2,0), (2,0), (6,1)]
private def elevenFix16_1 : List (ℕ × Bool) := []
private def elevenCombo16_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch16_1 : LPProof 11 elevenShape16 [2047] elevenFix16_1 := .leaf elevenCombo16_1 (by decide +kernel)
def elevenProof16 : LPProof 11 elevenShape16 [2047] [] := elevenBranch16_1
def elevenShape17 : OmissionShape := [(2,0), (2,0), (7,0)]
private def elevenFix17_1 : List (ℕ × Bool) := []
private def elevenCombo17_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 4),
  (92, .known 2047)
]
private def elevenBranch17_1 : LPProof 11 elevenShape17 [2047] elevenFix17_1 := .leaf elevenCombo17_1 (by decide +kernel)
def elevenProof17 : LPProof 11 elevenShape17 [2047] [] := elevenBranch17_1
def elevenShape18 : OmissionShape := [(2,0), (2,1), (2,1), (2,1)]
private def elevenFix18_1 : List (ℕ × Bool) := []
private def elevenCombo18_1 : ShapeLPCombo 11 := [
  (5, .union 19 1792),
  (6, .union 28 227),
  (5, .union 28 1795),
  (5, .union 31 224),
  (1, .union 31 1792),
  (5, .union 131 1792),
  (5, .union 224 1027),
  (1, .union 224 1795),
  (1, .score 0),
  (2, .score 4),
  (2, .score 7),
  (2, .score 10),
  (61, .known 2047)
]
private def elevenBranch18_1 : LPProof 11 elevenShape18 [2047] elevenFix18_1 := .leaf elevenCombo18_1 (by decide +kernel)
def elevenProof18 : LPProof 11 elevenShape18 [2047] [] := elevenBranch18_1
def elevenShape19 : OmissionShape := [(2,0), (2,1), (2,1), (3,0)]
private def elevenFix19_1 : List (ℕ × Bool) := []
private def elevenCombo19_1 : ShapeLPCombo 11 := [
  (2, .union 19 224),
  (3, .union 19 1792),
  (1, .union 28 224),
  (4, .union 28 227),
  (1, .union 28 1792),
  (6, .union 28 1795),
  (6, .union 31 224),
  (5, .union 131 1792),
  (1, .union 224 1792),
  (2, .union 227 1792),
  (1, .score 0),
  (2, .score 4),
  (2, .score 7),
  (2, .score 8),
  (62, .known 2047)
]
private def elevenBranch19_1 : LPProof 11 elevenShape19 [2047] elevenFix19_1 := .leaf elevenCombo19_1 (by decide +kernel)
def elevenProof19 : LPProof 11 elevenShape19 [2047] [] := elevenBranch19_1

end UnionClosedBoundary.FiniteMask
