import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape84 : OmissionShape := [(8,2)]
private def tenFix84_1 : List (ℕ × Bool) := []
private def tenCombo84_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (83, .score 0),
  (833, .known 1023)
]
private def tenBranch84_1 : LPProof 10 tenShape84 [1023] tenFix84_1 := .leaf tenCombo84_1 (by decide +kernel)
def tenProof84 : LPProof 10 tenShape84 [1023] [] := tenBranch84_1
def tenShape85 : OmissionShape := [(9,1)]
private def tenFix85_1 : List (ℕ × Bool) := []
private def tenCombo85_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (83, .score 0),
  (833, .known 1023)
]
private def tenBranch85_1 : LPProof 10 tenShape85 [1023] tenFix85_1 := .leaf tenCombo85_1 (by decide +kernel)
def tenProof85 : LPProof 10 tenShape85 [1023] [] := tenBranch85_1
def tenShape86 : OmissionShape := [(10,0)]
private def tenFix86_1 : List (ℕ × Bool) := []
private def tenCombo86_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (83, .score 0),
  (833, .known 1023)
]
private def tenBranch86_1 : LPProof 10 tenShape86 [1023] tenFix86_1 := .leaf tenCombo86_1 (by decide +kernel)
def tenProof86 : LPProof 10 tenShape86 [1023] [] := tenBranch86_1

end UnionClosedBoundary.FiniteMask
