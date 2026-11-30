import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape60 : OmissionShape := [(3,0), (3,4)]
private def tenFix60_1 : List (ℕ × Bool) := []
private def tenCombo60_1 : ShapeLPCombo 10 := [
  (69, .unit 0),
  (45, .union 7 448),
  (45, .union 7 896),
  (39, .union 135 704),
  (5, .union 135 832),
  (16, .union 448 896),
  (22, .union 704 832),
  (26, .score 0),
  (12, .score 6),
  (7, .score 7),
  (12, .score 8),
  (12, .score 9),
  (689, .known 1023)
]
private def tenBranch60_1 : LPProof 10 tenShape60 [1023] tenFix60_1 := .leaf tenCombo60_1 (by decide +kernel)
def tenProof60 : LPProof 10 tenShape60 [1023] [] := tenBranch60_1
def tenShape61 : OmissionShape := [(3,0), (4,3)]
private def tenFix61_1 : List (ℕ × Bool) := []
private def tenCombo61_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 7 896),
  (19, .union 7 1016),
  (39, .score 0),
  (30, .score 7),
  (6, .score 8),
  (6, .score 9),
  (788, .known 1023)
]
private def tenBranch61_1 : LPProof 10 tenShape61 [1023] tenFix61_1 := .leaf tenCombo61_1 (by decide +kernel)
def tenProof61 : LPProof 10 tenShape61 [1023] [] := tenBranch61_1
def tenShape62 : OmissionShape := [(3,0), (5,2)]
private def tenFix62_1 : List (ℕ × Bool) := []
private def tenCombo62_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (42, .score 0),
  (32, .score 3),
  (5, .score 8),
  (5, .score 9),
  (792, .known 1023)
]
private def tenBranch62_1 : LPProof 10 tenShape62 [1023] tenFix62_1 := .leaf tenCombo62_1 (by decide +kernel)
def tenProof62 : LPProof 10 tenShape62 [1023] [] := tenBranch62_1
def tenShape63 : OmissionShape := [(3,0), (6,1)]
private def tenFix63_1 : List (ℕ × Bool) := []
private def tenCombo63_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (42, .score 0),
  (37, .score 3),
  (5, .score 9),
  (792, .known 1023)
]
private def tenBranch63_1 : LPProof 10 tenShape63 [1023] tenFix63_1 := .leaf tenCombo63_1 (by decide +kernel)
def tenProof63 : LPProof 10 tenShape63 [1023] [] := tenBranch63_1

end UnionClosedBoundary.FiniteMask
