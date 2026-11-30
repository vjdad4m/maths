import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape24 : OmissionShape := [(2,0), (2,1), (5,1)]
private def elevenFix24_1 : List (ℕ × Bool) := []
private def elevenCombo24_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 4),
  (4, .score 10),
  (92, .known 2047)
]
private def elevenBranch24_1 : LPProof 11 elevenShape24 [2047] elevenFix24_1 := .leaf elevenCombo24_1 (by decide +kernel)
def elevenProof24 : LPProof 11 elevenShape24 [2047] [] := elevenBranch24_1
def elevenShape25 : OmissionShape := [(2,0), (2,1), (6,0)]
private def elevenFix25_1 : List (ℕ × Bool) := []
private def elevenCombo25_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (4, .score 4),
  (4, .score 5),
  (92, .known 2047)
]
private def elevenBranch25_1 : LPProof 11 elevenShape25 [2047] elevenFix25_1 := .leaf elevenCombo25_1 (by decide +kernel)
def elevenProof25 : LPProof 11 elevenShape25 [2047] [] := elevenBranch25_1
def elevenShape26 : OmissionShape := [(2,0), (2,2), (2,3)]
private def elevenFix26_1 : List (ℕ × Bool) := []
private def elevenCombo26_1 : ShapeLPCombo 11 := [
  (361, .union 19 771),
  (72, .union 19 1984),
  (433, .union 35 1792),
  (149, .union 60 1027),
  (39, .union 60 1792),
  (344, .union 60 1984),
  (114, .union 259 304),
  (401, .union 259 1312),
  (15, .union 259 1539),
  (135, .union 259 1792),
  (87, .union 259 1984),
  (41, .union 275 1984),
  (41, .union 291 1984),
  (50, .union 316 771),
  (360, .union 515 800),
  (360, .union 515 1568),
  (82, .union 560 1283),
  (360, .union 784 1027),
  (41, .union 784 1792),
  (41, .union 800 1792),
  (210, .union 1027 1552),
  (82, .union 1072 1283),
  (246, .union 1283 1296),
  (155, .union 1296 1539),
  (200, .union 1539 1984),
  (159, .union 1552 1984),
  (10, .union 1568 1984),
  (100, .score 0),
  (96, .score 4),
  (96, .score 5),
  (50, .score 8),
  (55, .score 9),
  (55, .score 10),
  (4963, .known 2047)
]
private def elevenBranch26_1 : LPProof 11 elevenShape26 [2047] elevenFix26_1 := .leaf elevenCombo26_1 (by decide +kernel)
def elevenProof26 : LPProof 11 elevenShape26 [2047] [] := elevenBranch26_1
def elevenShape27 : OmissionShape := [(2,0), (2,2), (3,2)]
private def elevenFix27_1 : List (ℕ × Bool) := []
private def elevenCombo27_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 4),
  (2, .score 5),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch27_1 : LPProof 11 elevenShape27 [2047] elevenFix27_1 := .leaf elevenCombo27_1 (by decide +kernel)
def elevenProof27 : LPProof 11 elevenShape27 [2047] [] := elevenBranch27_1

end UnionClosedBoundary.FiniteMask
