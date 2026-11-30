import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape84 : OmissionShape := [(2,3), (4,2)]
private def elevenFix84_1 : List (ℕ × Bool) := []
private def elevenCombo84_1 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 3),
  (1, .score 4),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch84_1 : LPProof 11 elevenShape84 [2047] elevenFix84_1 := .leaf elevenCombo84_1 (by decide +kernel)
def elevenProof84 : LPProof 11 elevenShape84 [2047] [] := elevenBranch84_1
def elevenShape85 : OmissionShape := [(2,3), (5,1)]
private def elevenFix85_1 : List (ℕ × Bool) := []
private def elevenCombo85_1 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 3),
  (2, .score 4),
  (2, .score 5),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch85_1 : LPProof 11 elevenShape85 [2047] elevenFix85_1 := .leaf elevenCombo85_1 (by decide +kernel)
def elevenProof85 : LPProof 11 elevenShape85 [2047] [] := elevenBranch85_1
def elevenShape86 : OmissionShape := [(2,3), (6,0)]
private def elevenFix86_1 : List (ℕ × Bool) := []
private def elevenCombo86_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (3, .score 4),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch86_1 : LPProof 11 elevenShape86 [2047] elevenFix86_1 := .leaf elevenCombo86_1 (by decide +kernel)
def elevenProof86 : LPProof 11 elevenShape86 [2047] [] := elevenBranch86_1
def elevenShape87 : OmissionShape := [(2,4), (3,2)]
private def elevenFix87_1 : List (ℕ × Bool) := []
private def elevenCombo87_1 : ShapeLPCombo 11 := [
  (8, .union 28 44),
  (20, .union 28 548),
  (28, .union 28 1048),
  (28, .union 44 524),
  (16, .union 44 552),
  (4, .union 44 1984),
  (4, .union 52 548),
  (28, .union 52 1036),
  (24, .union 52 1064),
  (12, .union 56 552),
  (28, .union 56 1060),
  (16, .union 56 1072),
  (28, .union 532 1044),
  (28, .union 536 1984),
  (4, .union 548 1064),
  (28, .union 560 1984),
  (12, .union 1072 1984),
  (8, .score 2),
  (8, .score 3),
  (8, .score 4),
  (8, .score 5),
  (12, .score 9),
  (12, .score 10),
  (623, .known 2047)
]
private def elevenBranch87_1 : LPProof 11 elevenShape87 [2047] elevenFix87_1 := .leaf elevenCombo87_1 (by decide +kernel)
def elevenProof87 : LPProof 11 elevenShape87 [2047] [] := elevenBranch87_1

end UnionClosedBoundary.FiniteMask
