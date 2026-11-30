import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape28 : OmissionShape := [(2,0), (4,4)]
private def tenFix28_1 : List (ℕ × Bool) := []
private def tenCombo28_1 : ShapeLPCombo 10 := [
  (71, .unit 0),
  (13, .union 67 131),
  (29, .union 67 259),
  (29, .union 67 448),
  (29, .union 131 259),
  (10, .union 131 448),
  (19, .union 131 515),
  (13, .union 448 704),
  (20, .score 0),
  (10, .score 6),
  (10, .score 7),
  (12, .score 8),
  (18, .score 9),
  (714, .known 1023)
]
private def tenBranch28_1 : LPProof 10 tenShape28 [1023] tenFix28_1 := .leaf tenCombo28_1 (by decide +kernel)
def tenProof28 : LPProof 10 tenShape28 [1023] [] := tenBranch28_1
def tenShape29 : OmissionShape := [(2,0), (5,3)]
private def tenFix29_1 : List (ℕ × Bool) := []
private def tenCombo29_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (32, .score 0),
  (4, .score 2),
  (16, .score 7),
  (16, .score 8),
  (16, .score 9),
  (833, .known 1023)
]
private def tenBranch29_1 : LPProof 10 tenShape29 [1023] tenFix29_1 := .leaf tenCombo29_1 (by decide +kernel)
def tenProof29 : LPProof 10 tenShape29 [1023] [] := tenBranch29_1
def tenShape30 : OmissionShape := [(2,0), (6,2)]
private def tenFix30_1 : List (ℕ × Bool) := []
private def tenCombo30_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (39, .score 0),
  (27, .score 2),
  (8, .score 8),
  (8, .score 9),
  (833, .known 1023)
]
private def tenBranch30_1 : LPProof 10 tenShape30 [1023] tenFix30_1 := .leaf tenCombo30_1 (by decide +kernel)
def tenProof30 : LPProof 10 tenShape30 [1023] [] := tenBranch30_1
def tenShape31 : OmissionShape := [(2,0), (7,1)]
private def tenFix31_1 : List (ℕ × Bool) := []
private def tenCombo31_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (39, .score 0),
  (36, .score 2),
  (8, .score 9),
  (833, .known 1023)
]
private def tenBranch31_1 : LPProof 10 tenShape31 [1023] tenFix31_1 := .leaf tenCombo31_1 (by decide +kernel)
def tenProof31 : LPProof 10 tenShape31 [1023] [] := tenBranch31_1

end UnionClosedBoundary.FiniteMask
