import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape64 : OmissionShape := [(2,1), (3,1), (4,0)]
private def elevenFix64_1 : List (ℕ × Bool) := []
private def elevenCombo64_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (4, .score 6),
  (4, .score 7),
  (92, .known 2047)
]
private def elevenBranch64_1 : LPProof 11 elevenShape64 [2047] elevenFix64_1 := .leaf elevenCombo64_1 (by decide +kernel)
def elevenProof64 : LPProof 11 elevenShape64 [2047] [] := elevenBranch64_1
def elevenShape65 : OmissionShape := [(2,1), (3,5)]
private def elevenFix65_1 : List (ℕ × Bool) := []
private def elevenCombo65_1 : ShapeLPCombo 11 := [
  (456, .union 7 704),
  (494, .union 7 1408),
  (55, .union 7 1600),
  (266, .union 263 1344),
  (266, .union 263 1664),
  (76, .union 448 704),
  (418, .union 448 1031),
  (38, .union 448 1600),
  (34, .union 519 1031),
  (498, .union 519 1600),
  (532, .union 832 1216),
  (59, .union 1031 1216),
  (97, .union 1031 1408),
  (325, .union 1344 1664),
  (160, .score 2),
  (76, .score 6),
  (76, .score 7),
  (76, .score 8),
  (76, .score 9),
  (68, .score 10),
  (5853, .known 2047)
]
private def elevenBranch65_1 : LPProof 11 elevenShape65 [2047] elevenFix65_1 := .leaf elevenCombo65_1 (by decide +kernel)
def elevenProof65 : LPProof 11 elevenShape65 [2047] [] := elevenBranch65_1
def elevenShape66 : OmissionShape := [(2,1), (4,0), (4,0)]
private def elevenFix66_1 : List (ℕ × Bool) := []
private def elevenCombo66_1 : ShapeLPCombo 11 := [
  (1, .score 2),
  (4, .score 3),
  (4, .score 7),
  (92, .known 2047)
]
private def elevenBranch66_1 : LPProof 11 elevenShape66 [2047] elevenFix66_1 := .leaf elevenCombo66_1 (by decide +kernel)
def elevenProof66 : LPProof 11 elevenShape66 [2047] [] := elevenBranch66_1
def elevenShape67 : OmissionShape := [(2,1), (4,4)]
private def elevenFix67_1 : List (ℕ × Bool) := []
private def elevenCombo67_1 : ShapeLPCombo 11 := [
  (1, .score 0),
  (2, .score 2),
  (1, .score 7),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch67_1 : LPProof 11 elevenShape67 [2047] elevenFix67_1 := .leaf elevenCombo67_1 (by decide +kernel)
def elevenProof67 : LPProof 11 elevenShape67 [2047] [] := elevenBranch67_1

end UnionClosedBoundary.FiniteMask
