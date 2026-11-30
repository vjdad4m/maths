import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape0 : OmissionShape := [(2,0), (2,0), (2,0), (2,0), (2,0)]
private def tenFix0_1 : List (ℕ × Bool) := []
private def tenCombo0_1 : ShapeLPCombo 10 := [
  (53, .unit 0),
  (82, .union 15 240),
  (14, .union 51 60),
  (68, .union 51 780),
  (14, .union 60 195),
  (14, .union 60 204),
  (54, .union 60 771),
  (54, .union 195 960),
  (68, .union 204 816),
  (11, .score 0),
  (9, .score 2),
  (9, .score 4),
  (11, .score 6),
  (12, .score 8),
  (526, .known 1023)
]
private def tenBranch0_1 : LPProof 10 tenShape0 [1023] tenFix0_1 := .leaf tenCombo0_1 (by decide +kernel)
def tenProof0 : LPProof 10 tenShape0 [1023] [] := tenBranch0_1
def tenShape1 : OmissionShape := [(2,0), (2,0), (2,0), (2,2)]
private def tenFix1_1 : List (ℕ × Bool) := []
private def tenCombo1_1 : ShapeLPCombo 10 := [
  (55, .unit 0),
  (55, .union 15 960),
  (18, .union 51 304),
  (36, .union 51 560),
  (12, .union 60 304),
  (42, .union 60 960),
  (9, .union 259 268),
  (35, .union 259 524),
  (23, .union 259 560),
  (30, .union 268 304),
  (28, .union 268 515),
  (7, .union 304 515),
  (36, .union 515 524),
  (12, .union 560 960),
  (12, .score 0),
  (12, .score 2),
  (12, .score 4),
  (9, .score 8),
  (9, .score 9),
  (545, .known 1023)
]
private def tenBranch1_1 : LPProof 10 tenShape1 [1023] tenFix1_1 := .leaf tenCombo1_1 (by decide +kernel)
def tenProof1 : LPProof 10 tenShape1 [1023] [] := tenBranch1_1
def tenShape2 : OmissionShape := [(2,0), (2,0), (2,0), (3,1)]
private def tenFix2_1 : List (ℕ × Bool) := []
private def tenCombo2_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (56, .union 15 51),
  (22, .union 15 960),
  (22, .union 51 960),
  (78, .union 60 960),
  (15, .score 0),
  (15, .score 2),
  (15, .score 4),
  (24, .score 9),
  (685, .known 1023)
]
private def tenBranch2_1 : LPProof 10 tenShape2 [1023] tenFix2_1 := .leaf tenCombo2_1 (by decide +kernel)
def tenProof2 : LPProof 10 tenShape2 [1023] [] := tenBranch2_1
def tenShape3 : OmissionShape := [(2,0), (2,0), (2,0), (4,0)]
private def tenFix3_1 : List (ℕ × Bool) := []
private def tenCombo3_1 : ShapeLPCombo 10 := [
  (70, .unit 0),
  (11, .union 15 60),
  (48, .union 15 960),
  (59, .union 51 960),
  (48, .union 60 960),
  (16, .score 0),
  (16, .score 2),
  (16, .score 4),
  (21, .score 6),
  (695, .known 1023)
]
private def tenBranch3_1 : LPProof 10 tenShape3 [1023] tenFix3_1 := .leaf tenCombo3_1 (by decide +kernel)
def tenProof3 : LPProof 10 tenShape3 [1023] [] := tenBranch3_1

end UnionClosedBoundary.FiniteMask
