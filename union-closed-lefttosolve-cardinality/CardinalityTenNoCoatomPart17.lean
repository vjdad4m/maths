import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape68 : OmissionShape := [(3,1), (6,0)]
private def tenFix68_1 : List (ℕ × Bool) := []
private def tenCombo68_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (39, .score 0),
  (3, .score 3),
  (42, .score 4),
  (792, .known 1023)
]
private def tenBranch68_1 : LPProof 10 tenShape68 [1023] tenFix68_1 := .leaf tenCombo68_1 (by decide +kernel)
def tenProof68 : LPProof 10 tenShape68 [1023] [] := tenBranch68_1
def tenShape69 : OmissionShape := [(3,2), (3,2)]
private def tenFix69_1 : List (ℕ × Bool) := []
private def tenCombo69_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (10, .score 0),
  (16, .score 3),
  (16, .score 4),
  (10, .score 5),
  (16, .score 8),
  (16, .score 9),
  (792, .known 1023)
]
private def tenBranch69_1 : LPProof 10 tenShape69 [1023] tenFix69_1 := .leaf tenCombo69_1 (by decide +kernel)
def tenProof69 : LPProof 10 tenShape69 [1023] [] := tenBranch69_1
def tenShape70 : OmissionShape := [(3,2), (4,1)]
private def tenFix70_1 : List (ℕ × Bool) := []
private def tenCombo70_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (35, .score 0),
  (3, .score 3),
  (3, .score 4),
  (41, .score 9),
  (792, .known 1023)
]
private def tenBranch70_1 : LPProof 10 tenShape70 [1023] tenFix70_1 := .leaf tenCombo70_1 (by decide +kernel)
def tenProof70 : LPProof 10 tenShape70 [1023] [] := tenBranch70_1
def tenShape71 : OmissionShape := [(3,2), (5,0)]
private def tenFix71_1 : List (ℕ × Bool) := []
private def tenCombo71_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (35, .score 0),
  (3, .score 3),
  (3, .score 4),
  (42, .score 5),
  (792, .known 1023)
]
private def tenBranch71_1 : LPProof 10 tenShape71 [1023] tenFix71_1 := .leaf tenCombo71_1 (by decide +kernel)
def tenProof71 : LPProof 10 tenShape71 [1023] [] := tenBranch71_1

end UnionClosedBoundary.FiniteMask
