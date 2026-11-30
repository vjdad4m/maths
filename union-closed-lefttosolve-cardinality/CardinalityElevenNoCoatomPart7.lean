import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape28 : OmissionShape := [(2,0), (2,2), (4,1)]
private def elevenFix28_1 : List (ℕ × Bool) := []
private def elevenCombo28_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 4),
  (2, .score 5),
  (3, .score 10),
  (92, .known 2047)
]
private def elevenBranch28_1 : LPProof 11 elevenShape28 [2047] elevenFix28_1 := .leaf elevenCombo28_1 (by decide +kernel)
def elevenProof28 : LPProof 11 elevenShape28 [2047] [] := elevenBranch28_1
def elevenShape29 : OmissionShape := [(2,0), (2,2), (5,0)]
private def elevenFix29_1 : List (ℕ × Bool) := []
private def elevenCombo29_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 4),
  (2, .score 5),
  (3, .score 6),
  (92, .known 2047)
]
private def elevenBranch29_1 : LPProof 11 elevenShape29 [2047] elevenFix29_1 := .leaf elevenCombo29_1 (by decide +kernel)
def elevenProof29 : LPProof 11 elevenShape29 [2047] [] := elevenBranch29_1
def elevenShape30 : OmissionShape := [(2,0), (2,3), (3,1)]
private def elevenFix30_1 : List (ℕ × Bool) := []
private def elevenCombo30_1 : ShapeLPCombo 11 := [
  (4, .union 19 112),
  (1, .union 19 1027),
  (1, .union 19 1984),
  (7, .union 35 1920),
  (7, .union 67 1920),
  (2, .union 124 1936),
  (3, .union 124 1984),
  (4, .union 1936 1952),
  (2, .union 1952 1984),
  (1, .score 0),
  (1, .score 4),
  (1, .score 5),
  (1, .score 6),
  (2, .score 10),
  (62, .known 2047)
]
private def elevenBranch30_1 : LPProof 11 elevenShape30 [2047] elevenFix30_1 := .leaf elevenCombo30_1 (by decide +kernel)
def elevenProof30 : LPProof 11 elevenShape30 [2047] [] := elevenBranch30_1
def elevenShape31 : OmissionShape := [(2,0), (2,3), (4,0)]
private def elevenFix31_1 : List (ℕ × Bool) := []
private def elevenCombo31_1 : ShapeLPCombo 11 := [
  (207, .score 0),
  (128, .score 4),
  (128, .score 5),
  (128, .score 6),
  (242, .score 7),
  (9167, .known 2047)
]
private def elevenBranch31_1 : LPProof 11 elevenShape31 [2047] elevenFix31_1 := .leaf elevenCombo31_1 (by decide +kernel)
def elevenProof31 : LPProof 11 elevenShape31 [2047] [] := elevenBranch31_1

end UnionClosedBoundary.FiniteMask
