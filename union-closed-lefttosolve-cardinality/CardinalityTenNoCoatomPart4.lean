import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape16 : OmissionShape := [(2,0), (2,2), (2,2)]
private def tenFix16_1 : List (ℕ × Bool) := []
private def tenCombo16_1 : ShapeLPCombo 10 := [
  (64, .unit 0),
  (14, .union 19 259),
  (50, .union 19 960),
  (50, .union 35 60),
  (14, .union 35 515),
  (50, .union 60 515),
  (50, .union 259 960),
  (15, .score 0),
  (12, .score 4),
  (12, .score 5),
  (12, .score 8),
  (12, .score 9),
  (642, .known 1023)
]
private def tenBranch16_1 : LPProof 10 tenShape16 [1023] tenFix16_1 := .leaf tenCombo16_1 (by decide +kernel)
def tenProof16 : LPProof 10 tenShape16 [1023] [] := tenBranch16_1
def tenShape17 : OmissionShape := [(2,0), (2,2), (3,1)]
private def tenFix17_1 : List (ℕ × Bool) := []
private def tenCombo17_1 : ShapeLPCombo 10 := [
  (69, .unit 0),
  (26, .union 19 60),
  (30, .union 19 960),
  (57, .union 35 960),
  (53, .union 60 960),
  (17, .score 0),
  (15, .score 4),
  (15, .score 5),
  (23, .score 9),
  (694, .known 1023)
]
private def tenBranch17_1 : LPProof 10 tenShape17 [1023] tenFix17_1 := .leaf tenCombo17_1 (by decide +kernel)
def tenProof17 : LPProof 10 tenShape17 [1023] [] := tenBranch17_1
def tenShape18 : OmissionShape := [(2,0), (2,2), (4,0)]
private def tenFix18_1 : List (ℕ × Bool) := []
private def tenCombo18_1 : ShapeLPCombo 10 := [
  (70, .unit 0),
  (11, .union 19 35),
  (46, .union 19 960),
  (46, .union 35 960),
  (59, .union 60 960),
  (16, .score 0),
  (16, .score 4),
  (16, .score 5),
  (22, .score 6),
  (698, .known 1023)
]
private def tenBranch18_1 : LPProof 10 tenShape18 [1023] tenFix18_1 := .leaf tenCombo18_1 (by decide +kernel)
def tenProof18 : LPProof 10 tenShape18 [1023] [] := tenBranch18_1
def tenShape19 : OmissionShape := [(2,0), (2,3), (3,0)]
private def tenFix19_1 : List (ℕ × Bool) := []
private def tenCombo19_1 : ShapeLPCombo 10 := [
  (58, .unit 0),
  (31, .union 19 896),
  (38, .union 19 960),
  (22, .union 35 124),
  (47, .union 35 896),
  (58, .union 67 912),
  (10, .union 67 960),
  (48, .union 112 928),
  (37, .union 124 896),
  (11, .union 928 960),
  (15, .score 0),
  (9, .score 4),
  (9, .score 5),
  (9, .score 6),
  (17, .score 7),
  (583, .known 1023)
]
private def tenBranch19_1 : LPProof 10 tenShape19 [1023] tenFix19_1 := .leaf tenCombo19_1 (by decide +kernel)
def tenProof19 : LPProof 10 tenShape19 [1023] [] := tenBranch19_1

end UnionClosedBoundary.FiniteMask
