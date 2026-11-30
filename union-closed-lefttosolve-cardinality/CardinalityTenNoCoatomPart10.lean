import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape40 : OmissionShape := [(2,1), (3,4)]
private def tenFix40_1 : List (ℕ × Bool) := []
private def tenCombo40_1 : ShapeLPCombo 10 := [
  (69, .unit 0),
  (30, .union 7 448),
  (8, .union 7 704),
  (53, .union 7 896),
  (11, .union 71 448),
  (11, .union 135 832),
  (11, .union 263 448),
  (7, .union 519 704),
  (4, .union 519 832),
  (38, .union 704 832),
  (8, .score 0),
  (18, .score 2),
  (11, .score 6),
  (11, .score 7),
  (11, .score 8),
  (11, .score 9),
  (689, .known 1023)
]
private def tenBranch40_1 : LPProof 10 tenShape40 [1023] tenFix40_1 := .leaf tenCombo40_1 (by decide +kernel)
def tenProof40 : LPProof 10 tenShape40 [1023] [] := tenBranch40_1
def tenShape41 : OmissionShape := [(2,1), (4,3)]
private def tenFix41_1 : List (ℕ × Bool) := []
private def tenCombo41_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 7 896),
  (19, .union 7 1016),
  (21, .score 0),
  (18, .score 2),
  (14, .score 7),
  (14, .score 8),
  (14, .score 9),
  (788, .known 1023)
]
private def tenBranch41_1 : LPProof 10 tenShape41 [1023] tenFix41_1 := .leaf tenCombo41_1 (by decide +kernel)
def tenProof41 : LPProof 10 tenShape41 [1023] [] := tenBranch41_1
def tenShape42 : OmissionShape := [(2,1), (5,2)]
private def tenFix42_1 : List (ℕ × Bool) := []
private def tenCombo42_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (36, .score 0),
  (6, .score 2),
  (5, .score 8),
  (37, .score 9),
  (792, .known 1023)
]
private def tenBranch42_1 : LPProof 10 tenShape42 [1023] tenFix42_1 := .leaf tenCombo42_1 (by decide +kernel)
def tenProof42 : LPProof 10 tenShape42 [1023] [] := tenBranch42_1
def tenShape43 : OmissionShape := [(2,1), (6,1)]
private def tenFix43_1 : List (ℕ × Bool) := []
private def tenCombo43_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (39, .score 0),
  (2, .score 2),
  (37, .score 3),
  (5, .score 9),
  (792, .known 1023)
]
private def tenBranch43_1 : LPProof 10 tenShape43 [1023] tenFix43_1 := .leaf tenCombo43_1 (by decide +kernel)
def tenProof43 : LPProof 10 tenShape43 [1023] [] := tenBranch43_1

end UnionClosedBoundary.FiniteMask
