import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape44 : OmissionShape := [(2,1), (7,0)]
private def tenFix44_1 : List (ℕ × Bool) := []
private def tenCombo44_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 7 1016),
  (39, .score 0),
  (2, .score 2),
  (42, .score 3),
  (792, .known 1023)
]
private def tenBranch44_1 : LPProof 10 tenShape44 [1023] tenFix44_1 := .leaf tenCombo44_1 (by decide +kernel)
def tenProof44 : LPProof 10 tenShape44 [1023] [] := tenBranch44_1
def tenShape45 : OmissionShape := [(2,2), (2,4)]
private def tenFix45_1 : List (ℕ × Bool) := []
private def tenCombo45_1 : ShapeLPCombo 10 := [
  (57, .unit 0),
  (24, .union 15 392),
  (41, .union 15 448),
  (16, .union 196 580),
  (16, .union 200 704),
  (16, .union 200 832),
  (8, .union 200 896),
  (16, .union 324 704),
  (24, .union 328 648),
  (16, .union 328 772),
  (16, .union 388 704),
  (16, .union 392 644),
  (16, .union 448 776),
  (41, .union 584 896),
  (16, .union 648 832),
  (8, .union 704 896),
  (24, .union 776 832),
  (14, .score 2),
  (10, .score 3),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (569, .known 1023)
]
private def tenBranch45_1 : LPProof 10 tenShape45 [1023] tenFix45_1 := .leaf tenCombo45_1 (by decide +kernel)
def tenProof45 : LPProof 10 tenShape45 [1023] [] := tenBranch45_1
def tenShape46 : OmissionShape := [(2,2), (3,0), (3,0)]
private def tenFix46_1 : List (ℕ × Bool) := []
private def tenCombo46_1 : ShapeLPCombo 10 := [
  (64, .unit 0),
  (73, .union 15 896),
  (28, .union 112 896),
  (26, .union 112 900),
  (64, .union 112 904),
  (38, .union 120 896),
  (16, .score 2),
  (12, .score 3),
  (20, .score 4),
  (17, .score 7),
  (642, .known 1023)
]
private def tenBranch46_1 : LPProof 10 tenShape46 [1023] tenFix46_1 := .leaf tenCombo46_1 (by decide +kernel)
def tenProof46 : LPProof 10 tenShape46 [1023] [] := tenBranch46_1
def tenShape47 : OmissionShape := [(2,2), (3,3)]
private def tenFix47_1 : List (ℕ × Bool) := []
private def tenCombo47_1 : ShapeLPCombo 10 := [
  (81, .unit 0),
  (31, .union 15 896),
  (22, .union 15 1008),
  (2, .score 0),
  (18, .score 2),
  (18, .score 3),
  (14, .score 7),
  (14, .score 8),
  (14, .score 9),
  (786, .known 1023)
]
private def tenBranch47_1 : LPProof 10 tenShape47 [1023] tenFix47_1 := .leaf tenCombo47_1 (by decide +kernel)
def tenProof47 : LPProof 10 tenShape47 [1023] [] := tenBranch47_1

end UnionClosedBoundary.FiniteMask
