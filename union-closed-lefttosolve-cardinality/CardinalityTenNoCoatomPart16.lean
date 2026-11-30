import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape64 : OmissionShape := [(3,0), (7,0)]
private def tenFix64_1 : List (ℕ × Bool) := []
private def tenCombo64_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (42, .score 0),
  (42, .score 3),
  (792, .known 1023)
]
private def tenBranch64_1 : LPProof 10 tenShape64 [1023] tenFix64_1 := .leaf tenCombo64_1 (by decide +kernel)
def tenProof64 : LPProof 10 tenShape64 [1023] [] := tenBranch64_1
def tenShape65 : OmissionShape := [(3,1), (3,3)]
private def tenFix65_1 : List (ℕ × Bool) := []
private def tenCombo65_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 15 896),
  (22, .union 15 1008),
  (21, .score 0),
  (18, .score 3),
  (14, .score 7),
  (14, .score 8),
  (14, .score 9),
  (786, .known 1023)
]
private def tenBranch65_1 : LPProof 10 tenShape65 [1023] tenFix65_1 := .leaf tenCombo65_1 (by decide +kernel)
def tenProof65 : LPProof 10 tenShape65 [1023] [] := tenBranch65_1
def tenShape66 : OmissionShape := [(3,1), (4,2)]
private def tenFix66_1 : List (ℕ × Bool) := []
private def tenCombo66_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (2, .score 0),
  (40, .score 3),
  (34, .score 4),
  (4, .score 8),
  (4, .score 9),
  (792, .known 1023)
]
private def tenBranch66_1 : LPProof 10 tenShape66 [1023] tenFix66_1 := .leaf tenCombo66_1 (by decide +kernel)
def tenProof66 : LPProof 10 tenShape66 [1023] [] := tenBranch66_1
def tenShape67 : OmissionShape := [(3,1), (5,1)]
private def tenFix67_1 : List (ℕ × Bool) := []
private def tenCombo67_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (39, .score 0),
  (3, .score 3),
  (38, .score 4),
  (4, .score 9),
  (792, .known 1023)
]
private def tenBranch67_1 : LPProof 10 tenShape67 [1023] tenFix67_1 := .leaf tenCombo67_1 (by decide +kernel)
def tenProof67 : LPProof 10 tenShape67 [1023] [] := tenBranch67_1

end UnionClosedBoundary.FiniteMask
