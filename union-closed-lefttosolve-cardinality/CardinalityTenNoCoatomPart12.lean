import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape48 : OmissionShape := [(2,2), (4,2)]
private def tenFix48_1 : List (ℕ × Bool) := []
private def tenCombo48_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (10, .score 0),
  (16, .score 2),
  (16, .score 3),
  (10, .score 4),
  (16, .score 8),
  (16, .score 9),
  (792, .known 1023)
]
private def tenBranch48_1 : LPProof 10 tenShape48 [1023] tenFix48_1 := .leaf tenCombo48_1 (by decide +kernel)
def tenProof48 : LPProof 10 tenShape48 [1023] [] := tenBranch48_1
def tenShape49 : OmissionShape := [(2,2), (5,1)]
private def tenFix49_1 : List (ℕ × Bool) := []
private def tenCombo49_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (36, .score 0),
  (3, .score 2),
  (3, .score 3),
  (42, .score 9),
  (792, .known 1023)
]
private def tenBranch49_1 : LPProof 10 tenShape49 [1023] tenFix49_1 := .leaf tenCombo49_1 (by decide +kernel)
def tenProof49 : LPProof 10 tenShape49 [1023] [] := tenBranch49_1
def tenShape50 : OmissionShape := [(2,2), (6,0)]
private def tenFix50_1 : List (ℕ × Bool) := []
private def tenCombo50_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (36, .score 0),
  (3, .score 2),
  (3, .score 3),
  (42, .score 4),
  (792, .known 1023)
]
private def tenBranch50_1 : LPProof 10 tenShape50 [1023] tenFix50_1 := .leaf tenCombo50_1 (by decide +kernel)
def tenProof50 : LPProof 10 tenShape50 [1023] [] := tenBranch50_1
def tenShape51 : OmissionShape := [(2,3), (2,3)]
private def tenFix51_1 : List (ℕ × Bool) := []
private def tenCombo51_1 : ShapeLPCombo 10 := [
  (57, .unit 0),
  (9, .union 28 268),
  (1, .union 28 784),
  (12, .union 140 536),
  (1, .union 148 536),
  (13, .union 152 776),
  (5, .union 268 536),
  (4, .union 276 532),
  (16, .union 280 648),
  (5, .union 388 992),
  (17, .union 392 536),
  (7, .union 400 536),
  (1, .union 524 644),
  (37, .union 524 648),
  (12, .union 524 992),
  (36, .union 532 896),
  (10, .union 536 896),
  (40, .union 644 992),
  (43, .union 656 776),
  (44, .union 772 784),
  (11, .score 2),
  (9, .score 3),
  (11, .score 4),
  (11, .score 7),
  (10, .score 8),
  (5, .score 9),
  (571, .known 1023)
]
private def tenBranch51_1 : LPProof 10 tenShape51 [1023] tenFix51_1 := .leaf tenCombo51_1 (by decide +kernel)
def tenProof51 : LPProof 10 tenShape51 [1023] [] := tenBranch51_1

end UnionClosedBoundary.FiniteMask
