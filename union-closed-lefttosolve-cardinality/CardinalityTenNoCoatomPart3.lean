import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape12 : OmissionShape := [(2,0), (2,1), (2,3)]
private def tenFix12_1 : List (ℕ × Bool) := []
private def tenCombo12_1 : ShapeLPCombo 10 := [
  (58, .unit 0),
  (11, .union 19 284),
  (45, .union 28 259),
  (68, .union 28 515),
  (26, .union 131 156),
  (15, .union 131 896),
  (27, .union 131 992),
  (32, .union 156 540),
  (23, .union 259 896),
  (16, .union 284 540),
  (31, .union 284 992),
  (9, .union 540 896),
  (15, .score 0),
  (17, .score 4),
  (9, .score 7),
  (9, .score 8),
  (9, .score 9),
  (580, .known 1023)
]
private def tenBranch12_1 : LPProof 10 tenShape12 [1023] tenFix12_1 := .leaf tenCombo12_1 (by decide +kernel)
def tenProof12 : LPProof 10 tenShape12 [1023] [] := tenBranch12_1
def tenShape13 : OmissionShape := [(2,0), (2,1), (3,2)]
private def tenFix13_1 : List (ℕ × Bool) := []
private def tenCombo13_1 : ShapeLPCombo 10 := [
  (70, .unit 0),
  (13, .union 19 259),
  (18, .union 28 259),
  (31, .union 28 515),
  (70, .union 28 992),
  (31, .union 259 515),
  (15, .score 0),
  (23, .score 4),
  (16, .score 8),
  (16, .score 9),
  (698, .known 1023)
]
private def tenBranch13_1 : LPProof 10 tenShape13 [1023] tenFix13_1 := .leaf tenCombo13_1 (by decide +kernel)
def tenProof13 : LPProof 10 tenShape13 [1023] [] := tenBranch13_1
def tenShape14 : OmissionShape := [(2,0), (2,1), (4,1)]
private def tenFix14_1 : List (ℕ × Bool) := []
private def tenCombo14_1 : ShapeLPCombo 10 := [
  (76, .unit 0),
  (7, .union 19 515),
  (7, .union 19 992),
  (69, .union 28 992),
  (8, .score 0),
  (34, .score 4),
  (35, .score 9),
  (764, .known 1023)
]
private def tenBranch14_1 : LPProof 10 tenShape14 [1023] tenFix14_1 := .leaf tenCombo14_1 (by decide +kernel)
def tenProof14 : LPProof 10 tenShape14 [1023] [] := tenBranch14_1
def tenShape15 : OmissionShape := [(2,0), (2,1), (5,0)]
private def tenFix15_1 : List (ℕ × Bool) := []
private def tenCombo15_1 : ShapeLPCombo 10 := [
  (77, .unit 0),
  (16, .union 19 992),
  (57, .union 28 992),
  (2, .union 31 992),
  (6, .score 0),
  (36, .score 4),
  (35, .score 5),
  (771, .known 1023)
]
private def tenBranch15_1 : LPProof 10 tenShape15 [1023] tenFix15_1 := .leaf tenCombo15_1 (by decide +kernel)
def tenProof15 : LPProof 10 tenShape15 [1023] [] := tenBranch15_1

end UnionClosedBoundary.FiniteMask
