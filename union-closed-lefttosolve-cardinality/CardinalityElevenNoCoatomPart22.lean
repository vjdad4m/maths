import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape88 : OmissionShape := [(2,4), (4,1)]
private def elevenFix88_1 : List (ℕ × Bool) := []
private def elevenCombo88_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (3, .score 10),
  (92, .known 2047)
]
private def elevenBranch88_1 : LPProof 11 elevenShape88 [2047] elevenFix88_1 := .leaf elevenCombo88_1 (by decide +kernel)
def elevenProof88 : LPProof 11 elevenShape88 [2047] [] := elevenBranch88_1
def elevenShape89 : OmissionShape := [(2,4), (5,0)]
private def elevenFix89_1 : List (ℕ × Bool) := []
private def elevenCombo89_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (1, .score 3),
  (1, .score 4),
  (1, .score 5),
  (3, .score 6),
  (92, .known 2047)
]
private def elevenBranch89_1 : LPProof 11 elevenShape89 [2047] elevenFix89_1 := .leaf elevenCombo89_1 (by decide +kernel)
def elevenProof89 : LPProof 11 elevenShape89 [2047] [] := elevenBranch89_1
def elevenShape90 : OmissionShape := [(2,5), (3,1)]
private def elevenFix90_1 : List (ℕ × Bool) := []
private def elevenCombo90_1 : ShapeLPCombo 11 := [
  (5, .union 28 112),
  (46, .union 28 1928),
  (45, .union 44 1920),
  (6, .union 44 1928),
  (51, .union 52 1984),
  (50, .union 56 100),
  (1, .union 56 1936),
  (45, .union 76 1936),
  (6, .union 76 1952),
  (23, .union 84 104),
  (28, .union 84 1920),
  (33, .union 88 1920),
  (18, .union 88 1924),
  (1, .union 100 1984),
  (28, .union 104 1924),
  (46, .union 112 1952),
  (6, .union 1924 1936),
  (7, .score 2),
  (7, .score 3),
  (7, .score 4),
  (7, .score 5),
  (7, .score 6),
  (14, .score 10),
  (516, .known 2047)
]
private def elevenBranch90_1 : LPProof 11 elevenShape90 [2047] elevenFix90_1 := .leaf elevenCombo90_1 (by decide +kernel)
def elevenProof90 : LPProof 11 elevenShape90 [2047] [] := elevenBranch90_1
def elevenShape91 : OmissionShape := [(2,5), (4,0)]
private def elevenFix91_1 : List (ℕ × Bool) := []
private def elevenCombo91_1 : ShapeLPCombo 11 := [
  (18, .union 28 100),
  (10, .union 28 112),
  (22, .union 28 1920),
  (46, .union 44 1924),
  (5, .union 44 1936),
  (51, .union 52 1984),
  (8, .union 56 84),
  (42, .union 56 1928),
  (1, .union 56 1984),
  (40, .union 76 112),
  (10, .union 76 1928),
  (43, .union 84 1952),
  (51, .union 88 1920),
  (33, .union 100 1920),
  (42, .union 104 1936),
  (9, .union 104 1952),
  (6, .union 1924 1936),
  (7, .score 2),
  (7, .score 3),
  (7, .score 4),
  (7, .score 5),
  (7, .score 6),
  (14, .score 7),
  (516, .known 2047)
]
private def elevenBranch91_1 : LPProof 11 elevenShape91 [2047] elevenFix91_1 := .leaf elevenCombo91_1 (by decide +kernel)
def elevenProof91 : LPProof 11 elevenShape91 [2047] [] := elevenBranch91_1

end UnionClosedBoundary.FiniteMask
