import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape120 : OmissionShape := [(4,0), (7,0)]
private def elevenFix120_1 : List (ℕ × Bool) := []
private def elevenCombo120_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 4),
  (92, .known 2047)
]
private def elevenBranch120_1 : LPProof 11 elevenShape120 [2047] elevenFix120_1 := .leaf elevenCombo120_1 (by decide +kernel)
def elevenProof120 : LPProof 11 elevenShape120 [2047] [] := elevenBranch120_1
def elevenShape121 : OmissionShape := [(4,1), (4,2)]
private def elevenFix121_1 : List (ℕ × Bool) := []
private def elevenCombo121_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch121_1 : LPProof 11 elevenShape121 [2047] elevenFix121_1 := .leaf elevenCombo121_1 (by decide +kernel)
def elevenProof121 : LPProof 11 elevenShape121 [2047] [] := elevenBranch121_1
def elevenShape122 : OmissionShape := [(4,1), (5,1)]
private def elevenFix122_1 : List (ℕ × Bool) := []
private def elevenCombo122_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 5),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch122_1 : LPProof 11 elevenShape122 [2047] elevenFix122_1 := .leaf elevenCombo122_1 (by decide +kernel)
def elevenProof122 : LPProof 11 elevenShape122 [2047] [] := elevenBranch122_1
def elevenShape123 : OmissionShape := [(4,1), (6,0)]
private def elevenFix123_1 : List (ℕ × Bool) := []
private def elevenCombo123_1 : ShapeLPCombo 11 := [
  (4, .score 0),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch123_1 : LPProof 11 elevenShape123 [2047] elevenFix123_1 := .leaf elevenCombo123_1 (by decide +kernel)
def elevenProof123 : LPProof 11 elevenShape123 [2047] [] := elevenBranch123_1

end UnionClosedBoundary.FiniteMask
