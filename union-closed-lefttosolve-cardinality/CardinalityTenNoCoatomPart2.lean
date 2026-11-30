import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape8 : OmissionShape := [(2,0), (2,0), (3,3)]
private def tenFix8_1 : List (ℕ × Bool) := []
private def tenCombo8_1 : ShapeLPCombo 10 := [
  (63, .unit 0),
  (53, .union 15 268),
  (46, .union 131 140),
  (6, .union 131 259),
  (6, .union 131 268),
  (14, .union 131 896),
  (4, .union 140 259),
  (28, .union 140 515),
  (28, .union 259 515),
  (39, .union 259 524),
  (22, .union 268 524),
  (15, .score 0),
  (14, .score 2),
  (11, .score 7),
  (10, .score 8),
  (13, .score 9),
  (628, .known 1023)
]
private def tenBranch8_1 : LPProof 10 tenShape8 [1023] tenFix8_1 := .leaf tenCombo8_1 (by decide +kernel)
def tenProof8 : LPProof 10 tenShape8 [1023] [] := tenBranch8_1
def tenShape9 : OmissionShape := [(2,0), (2,0), (4,2)]
private def tenFix9_1 : List (ℕ × Bool) := []
private def tenCombo9_1 : ShapeLPCombo 10 := [
  (74, .unit 0),
  (63, .union 15 268),
  (37, .union 259 524),
  (6, .union 268 515),
  (19, .score 0),
  (15, .score 2),
  (18, .score 8),
  (22, .score 9),
  (745, .known 1023)
]
private def tenBranch9_1 : LPProof 10 tenShape9 [1023] tenFix9_1 := .leaf tenCombo9_1 (by decide +kernel)
def tenProof9 : LPProof 10 tenShape9 [1023] [] := tenBranch9_1
def tenShape10 : OmissionShape := [(2,0), (2,0), (5,1)]
private def tenFix10_1 : List (ℕ × Bool) := []
private def tenCombo10_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (21, .score 0),
  (21, .score 2),
  (15, .score 4),
  (27, .score 9),
  (792, .known 1023)
]
private def tenBranch10_1 : LPProof 10 tenShape10 [1023] tenFix10_1 := .leaf tenCombo10_1 (by decide +kernel)
def tenProof10 : LPProof 10 tenShape10 [1023] [] := tenBranch10_1
def tenShape11 : OmissionShape := [(2,0), (2,0), (6,0)]
private def tenFix11_1 : List (ℕ × Bool) := []
private def tenCombo11_1 : ShapeLPCombo 10 := [
  (83, .unit 0),
  (42, .union 15 1008),
  (2, .score 0),
  (39, .score 2),
  (42, .score 4),
  (792, .known 1023)
]
private def tenBranch11_1 : LPProof 10 tenShape11 [1023] tenFix11_1 := .leaf tenCombo11_1 (by decide +kernel)
def tenProof11 : LPProof 10 tenShape11 [1023] [] := tenBranch11_1

end UnionClosedBoundary.FiniteMask
