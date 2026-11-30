import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape76 : OmissionShape := [(2,2), (3,4)]
private def elevenFix76_1 : List (ℕ × Bool) := []
private def elevenCombo76_1 : ShapeLPCombo 11 := [
  (23, .union 15 1408),
  (42, .union 15 1792),
  (16, .union 388 772),
  (21, .union 388 1408),
  (20, .union 392 896),
  (16, .union 644 896),
  (21, .union 644 1156),
  (20, .union 648 772),
  (1, .union 772 896),
  (20, .union 776 896),
  (16, .union 1156 1544),
  (20, .union 1160 1664),
  (13, .union 1284 1408),
  (24, .union 1284 1540),
  (16, .union 1288 1664),
  (4, .union 1288 1792),
  (13, .union 1540 1664),
  (4, .union 1544 1792),
  (8, .union 1664 1792),
  (11, .score 2),
  (13, .score 3),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (8, .score 10),
  (626, .known 2047)
]
private def elevenBranch76_1 : LPProof 11 elevenShape76 [2047] elevenFix76_1 := .leaf elevenCombo76_1 (by decide +kernel)
def elevenProof76 : LPProof 11 elevenShape76 [2047] [] := elevenBranch76_1
def elevenShape77 : OmissionShape := [(2,2), (4,3)]
private def elevenFix77_1 : List (ℕ × Bool) := []
private def elevenCombo77_1 : ShapeLPCombo 11 := [
  (2, .score 2),
  (2, .score 3),
  (2, .score 8),
  (1, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch77_1 : LPProof 11 elevenShape77 [2047] elevenFix77_1 := .leaf elevenCombo77_1 (by decide +kernel)
def elevenProof77 : LPProof 11 elevenShape77 [2047] [] := elevenBranch77_1
def elevenShape78 : OmissionShape := [(2,2), (5,2)]
private def elevenFix78_1 : List (ℕ × Bool) := []
private def elevenCombo78_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (4, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch78_1 : LPProof 11 elevenShape78 [2047] elevenFix78_1 := .leaf elevenCombo78_1 (by decide +kernel)
def elevenProof78 : LPProof 11 elevenShape78 [2047] [] := elevenBranch78_1
def elevenShape79 : OmissionShape := [(2,2), (6,1)]
private def elevenFix79_1 : List (ℕ × Bool) := []
private def elevenCombo79_1 : ShapeLPCombo 11 := [
  (4, .score 2),
  (4, .score 4),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch79_1 : LPProof 11 elevenShape79 [2047] elevenFix79_1 := .leaf elevenCombo79_1 (by decide +kernel)
def elevenProof79 : LPProof 11 elevenShape79 [2047] [] := elevenBranch79_1

end UnionClosedBoundary.FiniteMask
