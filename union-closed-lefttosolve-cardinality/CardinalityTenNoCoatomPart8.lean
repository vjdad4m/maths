import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape32 : OmissionShape := [(2,0), (8,0)]
private def tenFix32_1 : List (ℕ × Bool) := []
private def tenCombo32_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (39, .score 0),
  (44, .score 2),
  (833, .known 1023)
]
private def tenBranch32_1 : LPProof 10 tenShape32 [1023] tenFix32_1 := .leaf tenCombo32_1 (by decide +kernel)
def tenProof32 : LPProof 10 tenShape32 [1023] [] := tenBranch32_1
def tenShape33 : OmissionShape := [(2,1), (2,1), (2,2)]
private def tenFix33_1 : List (ℕ × Bool) := []
private def tenCombo33_1 : ShapeLPCombo 10 := [
  (64, .unit 0),
  (28, .union 7 56),
  (64, .union 7 312),
  (26, .union 7 568),
  (38, .union 56 263),
  (73, .union 56 960),
  (1, .score 0),
  (19, .score 2),
  (1, .score 3),
  (16, .score 5),
  (12, .score 8),
  (16, .score 9),
  (642, .known 1023)
]
private def tenBranch33_1 : LPProof 10 tenShape33 [1023] tenFix33_1 := .leaf tenCombo33_1 (by decide +kernel)
def tenProof33 : LPProof 10 tenShape33 [1023] [] := tenBranch33_1
def tenShape34 : OmissionShape := [(2,1), (2,1), (3,1)]
private def tenFix34_1 : List (ℕ × Bool) := []
private def tenCombo34_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (54, .union 7 960),
  (54, .union 56 960),
  (4, .score 0),
  (17, .score 2),
  (4, .score 3),
  (17, .score 5),
  (9, .score 6),
  (17, .score 9),
  (684, .known 1023)
]
private def tenBranch34_1 : LPProof 10 tenShape34 [1023] tenFix34_1 := .leaf tenCombo34_1 (by decide +kernel)
def tenProof34 : LPProof 10 tenShape34 [1023] [] := tenBranch34_1
def tenShape35 : OmissionShape := [(2,1), (2,1), (4,0)]
private def tenFix35_1 : List (ℕ × Bool) := []
private def tenCombo35_1 : ShapeLPCombo 10 := [
  (68, .unit 0),
  (72, .union 7 56),
  (88, .union 7 960),
  (20, .union 56 960),
  (4, .score 0),
  (12, .score 2),
  (4, .score 3),
  (22, .score 5),
  (26, .score 6),
  (684, .known 1023)
]
private def tenBranch35_1 : LPProof 10 tenShape35 [1023] tenFix35_1 := .leaf tenCombo35_1 (by decide +kernel)
def tenProof35 : LPProof 10 tenShape35 [1023] [] := tenBranch35_1

end UnionClosedBoundary.FiniteMask
