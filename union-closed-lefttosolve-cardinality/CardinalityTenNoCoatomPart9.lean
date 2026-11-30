import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape36 : OmissionShape := [(2,1), (2,2), (3,0)]
private def tenFix36_1 : List (ℕ × Bool) := []
private def tenCombo36_1 : ShapeLPCombo 10 := [
  (64, .unit 0),
  (37, .union 7 120),
  (28, .union 7 896),
  (64, .union 7 960),
  (64, .union 71 896),
  (37, .union 120 896),
  (1, .score 0),
  (17, .score 2),
  (17, .score 5),
  (10, .score 6),
  (18, .score 7),
  (642, .known 1023)
]
private def tenBranch36_1 : LPProof 10 tenShape36 [1023] tenFix36_1 := .leaf tenCombo36_1 (by decide +kernel)
def tenProof36 : LPProof 10 tenShape36 [1023] [] := tenBranch36_1
def tenShape37 : OmissionShape := [(2,1), (2,5)]
private def tenFix37_1 : List (ℕ × Bool) := []
private def tenCombo37_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (39, .union 7 800),
  (51, .union 7 832),
  (18, .union 39 608),
  (31, .union 39 896),
  (49, .union 71 448),
  (1, .union 135 224),
  (1, .union 135 352),
  (18, .union 135 416),
  (12, .union 135 800),
  (17, .union 135 896),
  (49, .union 224 263),
  (1, .union 224 416),
  (1, .union 352 448),
  (1, .union 352 608),
  (48, .union 352 672),
  (30, .union 416 608),
  (2, .union 416 704),
  (1, .union 448 896),
  (49, .union 519 704),
  (1, .union 608 672),
  (1, .union 672 896),
  (14, .score 2),
  (7, .score 5),
  (7, .score 6),
  (7, .score 7),
  (7, .score 8),
  (7, .score 9),
  (480, .known 1023)
]
private def tenBranch37_1 : LPProof 10 tenShape37 [1023] tenFix37_1 := .leaf tenCombo37_1 (by decide +kernel)
def tenProof37 : LPProof 10 tenShape37 [1023] [] := tenBranch37_1
def tenShape38 : OmissionShape := [(2,1), (3,0), (3,1)]
private def tenFix38_1 : List (ℕ × Bool) := []
private def tenCombo38_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (54, .union 7 960),
  (54, .union 56 960),
  (4, .score 0),
  (17, .score 2),
  (21, .score 3),
  (9, .score 6),
  (17, .score 9),
  (684, .known 1023)
]
private def tenBranch38_1 : LPProof 10 tenShape38 [1023] tenFix38_1 := .leaf tenCombo38_1 (by decide +kernel)
def tenProof38 : LPProof 10 tenShape38 [1023] [] := tenBranch38_1
def tenShape39 : OmissionShape := [(2,1), (3,0), (4,0)]
private def tenFix39_1 : List (ℕ × Bool) := []
private def tenCombo39_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (88, .union 7 960),
  (20, .union 56 960),
  (4, .score 0),
  (12, .score 2),
  (26, .score 3),
  (26, .score 6),
  (684, .known 1023)
]
private def tenBranch39_1 : LPProof 10 tenShape39 [1023] tenFix39_1 := .leaf tenCombo39_1 (by decide +kernel)
def tenProof39 : LPProof 10 tenShape39 [1023] [] := tenBranch39_1

end UnionClosedBoundary.FiniteMask
