import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape52 : OmissionShape := [(2,1), (2,1), (3,2)]
private def elevenFix52_1 : List (ℕ × Bool) := []
private def elevenCombo52_1 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 5),
  (2, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch52_1 : LPProof 11 elevenShape52 [2047] elevenFix52_1 := .leaf elevenCombo52_1 (by decide +kernel)
def elevenProof52 : LPProof 11 elevenShape52 [2047] [] := elevenBranch52_1
def elevenShape53 : OmissionShape := [(2,1), (2,1), (4,1)]
private def elevenFix53_1 : List (ℕ × Bool) := []
private def elevenCombo53_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (4, .score 5),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch53_1 : LPProof 11 elevenShape53 [2047] elevenFix53_1 := .leaf elevenCombo53_1 (by decide +kernel)
def elevenProof53 : LPProof 11 elevenShape53 [2047] [] := elevenBranch53_1
def elevenShape54 : OmissionShape := [(2,1), (2,1), (5,0)]
private def elevenFix54_1 : List (ℕ × Bool) := []
private def elevenCombo54_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (1, .score 5),
  (4, .score 6),
  (92, .known 2047)
]
private def elevenBranch54_1 : LPProof 11 elevenShape54 [2047] elevenFix54_1 := .leaf elevenCombo54_1 (by decide +kernel)
def elevenProof54 : LPProof 11 elevenShape54 [2047] [] := elevenBranch54_1
def elevenShape55 : OmissionShape := [(2,1), (2,2), (2,2)]
private def elevenFix55_1 : List (ℕ × Bool) := []
private def elevenCombo55_1 : ShapeLPCombo 11 := [
  (5, .score 0),
  (17, .score 2),
  (15, .score 5),
  (15, .score 6),
  (15, .score 9),
  (15, .score 10),
  (917, .known 2047)
]
private def elevenBranch55_1 : LPProof 11 elevenShape55 [2047] elevenFix55_1 := .leaf elevenCombo55_1 (by decide +kernel)
def elevenProof55 : LPProof 11 elevenShape55 [2047] [] := elevenBranch55_1

end UnionClosedBoundary.FiniteMask
