import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape60 : OmissionShape := [(1,1), (2,0), (4,2)]
private def tenOneFix60_1 : List (ℕ × Bool) := []
private def tenOneCombo60_1 : ShapeLPCombo 10 := [
  (44, .unit 0),
  (5, .union 14 515),
  (15, .union 259 515),
  (29, .union 259 1008),
  (25, .union 515 1008),
  (9, .score 1),
  (15, .score 2),
  (10, .score 8),
  (10, .score 9),
  (441, .known 1023),
  (397, .known 1022)
]
private def tenOneBranch60_1 : LPProof 10 tenOneShape60 (shapeKnown 10 tenOneShape60) tenOneFix60_1 := .leaf tenOneCombo60_1 (by decide +kernel)
def tenOneProof60 : LPProof 10 tenOneShape60 (shapeKnown 10 tenOneShape60) [] := tenOneBranch60_1
def tenOneShape61 : OmissionShape := [(1,1), (2,0), (5,1)]
private def tenOneFix61_1 : List (ℕ × Bool) := []
private def tenOneCombo61_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .union 14 1008),
  (16, .union 15 1008),
  (12, .score 1),
  (12, .score 2),
  (8, .score 4),
  (15, .score 9),
  (460, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch61_1 : LPProof 10 tenOneShape61 (shapeKnown 10 tenOneShape61) tenOneFix61_1 := .leaf tenOneCombo61_1 (by decide +kernel)
def tenOneProof61 : LPProof 10 tenOneShape61 (shapeKnown 10 tenOneShape61) [] := tenOneBranch61_1
def tenOneShape62 : OmissionShape := [(1,1), (2,0), (6,0)]
private def tenOneFix62_1 : List (ℕ × Bool) := []
private def tenOneCombo62_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .union 14 1008),
  (16, .union 15 1008),
  (2, .score 1),
  (22, .score 2),
  (23, .score 4),
  (460, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch62_1 : LPProof 10 tenOneShape62 (shapeKnown 10 tenOneShape62) tenOneFix62_1 := .leaf tenOneCombo62_1 (by decide +kernel)
def tenOneProof62 : LPProof 10 tenOneShape62 (shapeKnown 10 tenOneShape62) [] := tenOneBranch62_1
def tenOneShape63 : OmissionShape := [(1,1), (2,1), (2,3)]
private def tenOneFix63_1 : List (ℕ × Bool) := []
private def tenOneCombo63_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (2, .union 19 131),
  (2, .union 19 284),
  (39, .union 28 259),
  (7, .union 28 515),
  (31, .union 28 896),
  (17, .union 131 156),
  (15, .union 131 284),
  (5, .union 131 515),
  (13, .union 156 284),
  (13, .union 156 540),
  (13, .union 284 540),
  (27, .union 515 992),
  (2, .union 540 896),
  (15, .union 540 992),
  (10, .score 1),
  (11, .score 4),
  (6, .score 7),
  (6, .score 8),
  (6, .score 9),
  (380, .known 1023),
  (342, .known 1022)
]
private def tenOneBranch63_1 : LPProof 10 tenOneShape63 (shapeKnown 10 tenOneShape63) tenOneFix63_1 := .leaf tenOneCombo63_1 (by decide +kernel)
def tenOneProof63 : LPProof 10 tenOneShape63 (shapeKnown 10 tenOneShape63) [] := tenOneBranch63_1

end UnionClosedBoundary.FiniteMask
