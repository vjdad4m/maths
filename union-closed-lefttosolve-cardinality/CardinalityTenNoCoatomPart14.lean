import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape56 : OmissionShape := [(2,4), (4,0)]
private def tenFix56_1 : List (ℕ × Bool) := []
private def tenCombo56_1 : ShapeLPCombo 10 := [
  (69, .unit 0),
  (24, .union 28 56),
  (33, .union 28 960),
  (56, .union 44 960),
  (15, .union 52 56),
  (26, .union 52 968),
  (18, .union 56 960),
  (11, .score 2),
  (9, .score 3),
  (11, .score 4),
  (11, .score 5),
  (26, .score 6),
  (691, .known 1023)
]
private def tenBranch56_1 : LPProof 10 tenShape56 [1023] tenFix56_1 := .leaf tenCombo56_1 (by decide +kernel)
def tenProof56 : LPProof 10 tenShape56 [1023] [] := tenBranch56_1
def tenShape57 : OmissionShape := [(2,5), (3,0)]
private def tenFix57_1 : List (ℕ × Bool) := []
private def tenCombo57_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (51, .union 28 928),
  (51, .union 44 84),
  (2, .union 44 88),
  (25, .union 52 76),
  (29, .union 52 960),
  (32, .union 56 896),
  (19, .union 56 960),
  (3, .union 76 88),
  (23, .union 76 896),
  (3, .union 88 100),
  (3, .union 88 104),
  (36, .union 88 896),
  (1, .union 88 904),
  (1, .union 100 104),
  (49, .union 100 912),
  (47, .union 104 904),
  (51, .union 112 900),
  (7, .score 2),
  (7, .score 3),
  (7, .score 4),
  (7, .score 5),
  (7, .score 6),
  (14, .score 7),
  (480, .known 1023)
]
private def tenBranch57_1 : LPProof 10 tenShape57 [1023] tenFix57_1 := .leaf tenCombo57_1 (by decide +kernel)
def tenProof57 : LPProof 10 tenShape57 [1023] [] := tenBranch57_1
def tenShape58 : OmissionShape := [(3,0), (3,0), (3,1)]
private def tenFix58_1 : List (ℕ × Bool) := []
private def tenCombo58_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (54, .union 7 960),
  (54, .union 56 960),
  (21, .score 0),
  (21, .score 3),
  (9, .score 6),
  (17, .score 9),
  (684, .known 1023)
]
private def tenBranch58_1 : LPProof 10 tenShape58 [1023] tenFix58_1 := .leaf tenCombo58_1 (by decide +kernel)
def tenProof58 : LPProof 10 tenShape58 [1023] [] := tenBranch58_1
def tenShape59 : OmissionShape := [(3,0), (3,0), (4,0)]
private def tenFix59_1 : List (ℕ × Bool) := []
private def tenCombo59_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (20, .union 7 960),
  (88, .union 56 960),
  (26, .score 0),
  (16, .score 3),
  (26, .score 6),
  (684, .known 1023)
]
private def tenBranch59_1 : LPProof 10 tenShape59 [1023] tenFix59_1 := .leaf tenCombo59_1 (by decide +kernel)
def tenProof59 : LPProof 10 tenShape59 [1023] [] := tenBranch59_1

end UnionClosedBoundary.FiniteMask
