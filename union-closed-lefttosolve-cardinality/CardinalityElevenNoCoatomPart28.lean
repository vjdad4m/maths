import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape112 : OmissionShape := [(3,2), (5,1)]
private def elevenFix112_1 : List (ℕ × Bool) := []
private def elevenCombo112_1 : ShapeLPCombo 11 := [
  (4, .score 3),
  (4, .score 5),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch112_1 : LPProof 11 elevenShape112 [2047] elevenFix112_1 := .leaf elevenCombo112_1 (by decide +kernel)
def elevenProof112 : LPProof 11 elevenShape112 [2047] [] := elevenBranch112_1
def elevenShape113 : OmissionShape := [(3,2), (6,0)]
private def elevenFix113_1 : List (ℕ × Bool) := []
private def elevenCombo113_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch113_1 : LPProof 11 elevenShape113 [2047] elevenFix113_1 := .leaf elevenCombo113_1 (by decide +kernel)
def elevenProof113 : LPProof 11 elevenShape113 [2047] [] := elevenBranch113_1
def elevenShape114 : OmissionShape := [(3,3), (4,1)]
private def elevenFix114_1 : List (ℕ × Bool) := []
private def elevenCombo114_1 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (3, .score 5),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch114_1 : LPProof 11 elevenShape114 [2047] elevenFix114_1 := .leaf elevenCombo114_1 (by decide +kernel)
def elevenProof114 : LPProof 11 elevenShape114 [2047] [] := elevenBranch114_1
def elevenShape115 : OmissionShape := [(3,3), (5,0)]
private def elevenFix115_1 : List (ℕ × Bool) := []
private def elevenCombo115_1 : ShapeLPCombo 11 := [
  (1, .score 3),
  (1, .score 4),
  (3, .score 5),
  (4, .score 6),
  (92, .known 2047)
]
private def elevenBranch115_1 : LPProof 11 elevenShape115 [2047] elevenFix115_1 := .leaf elevenCombo115_1 (by decide +kernel)
def elevenProof115 : LPProof 11 elevenShape115 [2047] [] := elevenBranch115_1

end UnionClosedBoundary.FiniteMask
