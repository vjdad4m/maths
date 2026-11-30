import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape80 : OmissionShape := [(5,0), (5,0)]
private def tenFix80_1 : List (ℕ × Bool) := []
private def tenCombo80_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 31 992),
  (42, .score 0),
  (42, .score 5),
  (792, .known 1023)
]
private def tenBranch80_1 : LPProof 10 tenShape80 [1023] tenFix80_1 := .leaf tenCombo80_1 (by decide +kernel)
def tenProof80 : LPProof 10 tenShape80 [1023] [] := tenBranch80_1
def tenShape81 : OmissionShape := [(5,5)]
private def tenFix81_1 : List (ℕ × Bool) := []
private def tenCombo81_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (4, .score 0),
  (16, .score 5),
  (16, .score 6),
  (16, .score 7),
  (16, .score 8),
  (16, .score 9),
  (833, .known 1023)
]
private def tenBranch81_1 : LPProof 10 tenShape81 [1023] tenFix81_1 := .leaf tenCombo81_1 (by decide +kernel)
def tenProof81 : LPProof 10 tenShape81 [1023] [] := tenBranch81_1
def tenShape82 : OmissionShape := [(6,4)]
private def tenFix82_1 : List (ℕ × Bool) := []
private def tenCombo82_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (20, .score 0),
  (16, .score 6),
  (16, .score 7),
  (16, .score 8),
  (16, .score 9),
  (833, .known 1023)
]
private def tenBranch82_1 : LPProof 10 tenShape82 [1023] tenFix82_1 := .leaf tenCombo82_1 (by decide +kernel)
def tenProof82 : LPProof 10 tenShape82 [1023] [] := tenBranch82_1
def tenShape83 : OmissionShape := [(7,3)]
private def tenFix83_1 : List (ℕ × Bool) := []
private def tenCombo83_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (36, .score 0),
  (48, .score 7),
  (833, .known 1023)
]
private def tenBranch83_1 : LPProof 10 tenShape83 [1023] tenFix83_1 := .leaf tenCombo83_1 (by decide +kernel)
def tenProof83 : LPProof 10 tenShape83 [1023] [] := tenBranch83_1

end UnionClosedBoundary.FiniteMask
