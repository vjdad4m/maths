import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape76 : OmissionShape := [(1,1), (3,1), (4,0)]
private def tenOneFix76_1 : List (ℕ × Bool) := []
private def tenOneCombo76_1 : ShapeLPCombo 10 := [
  (45, .unit 0),
  (4, .union 35 60),
  (4, .union 35 960),
  (37, .union 60 960),
  (4, .score 1),
  (21, .score 5),
  (21, .score 6),
  (455, .known 1023),
  (409, .known 1022)
]
private def tenOneBranch76_1 : LPProof 10 tenOneShape76 (shapeKnown 10 tenOneShape76) tenOneFix76_1 := .leaf tenOneCombo76_1 (by decide +kernel)
def tenOneProof76 : LPProof 10 tenOneShape76 (shapeKnown 10 tenOneShape76) [] := tenOneBranch76_1
def tenOneShape77 : OmissionShape := [(1,1), (3,5)]
private def tenOneFix77_1 : List (ℕ × Bool) := []
private def tenOneCombo77_1 : ShapeLPCombo 10 := [
  (35, .unit 0),
  (5, .union 35 352),
  (30, .union 35 608),
  (10, .union 67 352),
  (25, .union 67 416),
  (3, .union 131 352),
  (33, .union 131 672),
  (8, .union 224 800),
  (28, .union 224 896),
  (35, .union 259 448),
  (5, .union 352 416),
  (3, .union 352 672),
  (5, .union 352 704),
  (5, .union 352 832),
  (5, .union 416 800),
  (28, .union 515 832),
  (8, .union 515 896),
  (5, .union 608 704),
  (23, .union 704 800),
  (3, .union 704 832),
  (10, .score 1),
  (5, .score 5),
  (5, .score 6),
  (5, .score 7),
  (5, .score 8),
  (5, .score 9),
  (351, .known 1023),
  (316, .known 1022)
]
private def tenOneBranch77_1 : LPProof 10 tenOneShape77 (shapeKnown 10 tenOneShape77) tenOneFix77_1 := .leaf tenOneCombo77_1 (by decide +kernel)
def tenOneProof77 : LPProof 10 tenOneShape77 (shapeKnown 10 tenOneShape77) [] := tenOneBranch77_1
def tenOneShape78 : OmissionShape := [(1,1), (4,0), (4,0)]
private def tenOneFix78_1 : List (ℕ × Bool) := []
private def tenOneCombo78_1 : ShapeLPCombo 10 := [
  (46, .unit 0),
  (41, .union 60 960),
  (4, .score 1),
  (21, .score 2),
  (21, .score 6),
  (456, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch78_1 : LPProof 10 tenOneShape78 (shapeKnown 10 tenOneShape78) tenOneFix78_1 := .leaf tenOneCombo78_1 (by decide +kernel)
def tenOneProof78 : LPProof 10 tenOneShape78 (shapeKnown 10 tenOneShape78) [] := tenOneBranch78_1
def tenOneShape79 : OmissionShape := [(1,1), (4,4)]
private def tenOneFix79_1 : List (ℕ × Bool) := []
private def tenOneCombo79_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (19, .union 67 259),
  (25, .union 67 515),
  (25, .union 131 259),
  (19, .union 131 515),
  (10, .score 1),
  (8, .score 6),
  (8, .score 7),
  (8, .score 8),
  (8, .score 9),
  (435, .known 1023),
  (391, .known 1022)
]
private def tenOneBranch79_1 : LPProof 10 tenOneShape79 (shapeKnown 10 tenOneShape79) tenOneFix79_1 := .leaf tenOneCombo79_1 (by decide +kernel)
def tenOneProof79 : LPProof 10 tenOneShape79 (shapeKnown 10 tenOneShape79) [] := tenOneBranch79_1

end UnionClosedBoundary.FiniteMask
