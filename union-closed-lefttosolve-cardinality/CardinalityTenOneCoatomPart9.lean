import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape36 : OmissionShape := [(1,0), (3,0), (5,1)]
private def tenOneFix36_1 : List (ℕ × Bool) := []
private def tenOneCombo36_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 14 1009),
  (24, .union 15 1008),
  (24, .score 1),
  (21, .score 4),
  (3, .score 9),
  (429, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch36_1 : LPProof 10 tenOneShape36 (shapeKnown 10 tenOneShape36) tenOneFix36_1 := .leaf tenOneCombo36_1 (by decide +kernel)
def tenOneProof36 : LPProof 10 tenOneShape36 (shapeKnown 10 tenOneShape36) [] := tenOneBranch36_1
def tenOneShape37 : OmissionShape := [(1,0), (3,0), (6,0)]
private def tenOneFix37_1 : List (ℕ × Bool) := []
private def tenOneCombo37_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 14 1009),
  (24, .union 15 1008),
  (24, .score 1),
  (24, .score 4),
  (429, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch37_1 : LPProof 10 tenOneShape37 (shapeKnown 10 tenOneShape37) tenOneFix37_1 := .leaf tenOneCombo37_1 (by decide +kernel)
def tenOneProof37 : LPProof 10 tenOneShape37 (shapeKnown 10 tenOneShape37) [] := tenOneBranch37_1
def tenOneShape38 : OmissionShape := [(1,0), (3,1), (3,2)]
private def tenOneFix38_1 : List (ℕ × Bool) := []
private def tenOneCombo38_1 : ShapeLPCombo 10 := [
  (50, .unit 0),
  (12, .union 30 769),
  (31, .union 30 992),
  (10, .union 31 992),
  (3, .score 0),
  (10, .score 1),
  (13, .score 4),
  (12, .score 8),
  (12, .score 9),
  (491, .known 1023),
  (357, .known 1022)
]
private def tenOneBranch38_1 : LPProof 10 tenOneShape38 (shapeKnown 10 tenOneShape38) tenOneFix38_1 := .leaf tenOneCombo38_1 (by decide +kernel)
def tenOneProof38 : LPProof 10 tenOneShape38 (shapeKnown 10 tenOneShape38) [] := tenOneBranch38_1
def tenOneShape39 : OmissionShape := [(1,0), (3,1), (4,1)]
private def tenOneFix39_1 : List (ℕ × Bool) := []
private def tenOneCombo39_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 30 992),
  (24, .union 31 993),
  (20, .score 1),
  (3, .score 4),
  (24, .score 9),
  (452, .known 1023),
  (405, .known 1022)
]
private def tenOneBranch39_1 : LPProof 10 tenOneShape39 (shapeKnown 10 tenOneShape39) tenOneFix39_1 := .leaf tenOneCombo39_1 (by decide +kernel)
def tenOneProof39 : LPProof 10 tenOneShape39 (shapeKnown 10 tenOneShape39) [] := tenOneBranch39_1

end UnionClosedBoundary.FiniteMask
