import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape96 : OmissionShape := [(3,0), (3,1), (3,1)]
private def elevenFix96_1 : List (ℕ × Bool) := []
private def elevenCombo96_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 6),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch96_1 : LPProof 11 elevenShape96 [2047] elevenFix96_1 := .leaf elevenCombo96_1 (by decide +kernel)
def elevenProof96 : LPProof 11 elevenShape96 [2047] [] := elevenBranch96_1
def elevenShape97 : OmissionShape := [(3,0), (3,1), (4,0)]
private def elevenFix97_1 : List (ℕ × Bool) := []
private def elevenCombo97_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 6),
  (4, .score 7),
  (92, .known 2047)
]
private def elevenBranch97_1 : LPProof 11 elevenShape97 [2047] elevenFix97_1 := .leaf elevenCombo97_1 (by decide +kernel)
def elevenProof97 : LPProof 11 elevenShape97 [2047] [] := elevenBranch97_1
def elevenShape98 : OmissionShape := [(3,0), (3,5)]
private def elevenFix98_1 : List (ℕ × Bool) := []
private def elevenCombo98_1 : ShapeLPCombo 11 := [
  (47, .union 7 1216),
  (50, .union 7 1344),
  (28, .union 71 519),
  (22, .union 71 1600),
  (50, .union 135 1664),
  (50, .union 263 1792),
  (1, .union 519 832),
  (21, .union 519 896),
  (40, .union 832 1408),
  (17, .union 896 1031),
  (3, .union 896 1216),
  (19, .union 1031 1408),
  (36, .union 1031 1600),
  (9, .union 1216 1792),
  (9, .union 1344 1664),
  (15, .score 0),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (5, .score 10),
  (549, .known 2047)
]
private def elevenBranch98_1 : LPProof 11 elevenShape98 [2047] elevenFix98_1 := .leaf elevenCombo98_1 (by decide +kernel)
def elevenProof98 : LPProof 11 elevenShape98 [2047] [] := elevenBranch98_1
def elevenShape99 : OmissionShape := [(3,0), (4,0), (4,0)]
private def elevenFix99_1 : List (ℕ × Bool) := []
private def elevenCombo99_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 3),
  (4, .score 7),
  (92, .known 2047)
]
private def elevenBranch99_1 : LPProof 11 elevenShape99 [2047] elevenFix99_1 := .leaf elevenCombo99_1 (by decide +kernel)
def elevenProof99 : LPProof 11 elevenShape99 [2047] [] := elevenBranch99_1

end UnionClosedBoundary.FiniteMask
