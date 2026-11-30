import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape96 : OmissionShape := [(1,2), (3,0), (4,0)]
private def tenOneFix96_1 : List (ℕ × Bool) := []
private def tenOneCombo96_1 : ShapeLPCombo 10 := [
  (41, .unit 0),
  (42, .union 7 56),
  (3, .union 7 58),
  (23, .union 7 960),
  (39, .union 56 960),
  (34, .union 58 60),
  (3, .union 60 960),
  (7, .score 1),
  (7, .score 2),
  (12, .score 3),
  (15, .score 6),
  (408, .known 1023),
  (367, .known 1022)
]
private def tenOneBranch96_1 : LPProof 10 tenOneShape96 (shapeKnown 10 tenOneShape96) tenOneFix96_1 := .leaf tenOneCombo96_1 (by decide +kernel)
def tenOneProof96 : LPProof 10 tenOneShape96 (shapeKnown 10 tenOneShape96) [] := tenOneBranch96_1
def tenOneShape97 : OmissionShape := [(1,2), (3,4)]
private def tenOneFix97_1 : List (ℕ × Bool) := []
private def tenOneCombo97_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (12, .union 7 704),
  (26, .union 7 770),
  (12, .union 194 448),
  (12, .union 194 644),
  (2, .union 194 896),
  (12, .union 196 832),
  (7, .union 322 704),
  (19, .union 322 832),
  (12, .union 324 704),
  (24, .union 386 578),
  (2, .union 386 704),
  (12, .union 388 896),
  (26, .union 448 642),
  (2, .union 578 832),
  (12, .union 580 896),
  (5, .union 704 832),
  (12, .union 772 896),
  (7, .score 1),
  (9, .score 2),
  (5, .score 6),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (377, .known 1023),
  (340, .known 1022)
]
private def tenOneBranch97_1 : LPProof 10 tenOneShape97 (shapeKnown 10 tenOneShape97) tenOneFix97_1 := .leaf tenOneCombo97_1 (by decide +kernel)
def tenOneProof97 : LPProof 10 tenOneShape97 (shapeKnown 10 tenOneShape97) [] := tenOneBranch97_1
def tenOneShape98 : OmissionShape := [(1,2), (4,3)]
private def tenOneFix98_1 : List (ℕ × Bool) := []
private def tenOneCombo98_1 : ShapeLPCombo 10 := [
  (47, .unit 0),
  (18, .union 7 896),
  (11, .union 7 1016),
  (12, .score 1),
  (11, .score 2),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (456, .known 1023),
  (421, .known 1022)
]
private def tenOneBranch98_1 : LPProof 10 tenOneShape98 (shapeKnown 10 tenOneShape98) tenOneFix98_1 := .leaf tenOneCombo98_1 (by decide +kernel)
def tenOneProof98 : LPProof 10 tenOneShape98 (shapeKnown 10 tenOneShape98) [] := tenOneBranch98_1
def tenOneShape99 : OmissionShape := [(1,2), (5,2)]
private def tenOneFix99_1 : List (ℕ × Bool) := []
private def tenOneCombo99_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (24, .union 7 1016),
  (12, .score 1),
  (12, .score 2),
  (9, .score 3),
  (12, .score 8),
  (3, .score 9),
  (452, .known 1023),
  (429, .known 1022)
]
private def tenOneBranch99_1 : LPProof 10 tenOneShape99 (shapeKnown 10 tenOneShape99) tenOneFix99_1 := .leaf tenOneCombo99_1 (by decide +kernel)
def tenOneProof99 : LPProof 10 tenOneShape99 (shapeKnown 10 tenOneShape99) [] := tenOneBranch99_1

end UnionClosedBoundary.FiniteMask
