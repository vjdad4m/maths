import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape108 : OmissionShape := [(1,3), (2,4)]
private def tenOneFix108_1 : List (ℕ × Bool) := []
private def tenOneCombo108_1 : ShapeLPCombo 10 := [
  (256, .unit 0),
  (228, .union 14 832),
  (256, .union 15 642),
  (68, .union 70 74),
  (61, .union 70 140),
  (45, .union 70 324),
  (2, .union 70 386),
  (66, .union 70 832),
  (45, .union 74 328),
  (129, .union 74 772),
  (68, .union 76 200),
  (7, .union 76 324),
  (167, .union 76 896),
  (85, .union 134 140),
  (68, .union 134 194),
  (49, .union 134 200),
  (25, .union 134 704),
  (228, .union 138 704),
  (81, .union 140 322),
  (151, .union 194 644),
  (23, .union 194 704),
  (242, .union 196 266),
  (78, .union 200 262),
  (45, .union 200 392),
  (2, .union 200 524),
  (168, .union 262 328),
  (4, .union 266 770),
  (37, .union 268 324),
  (208, .union 268 522),
  (45, .union 322 386),
  (134, .union 322 772),
  (74, .union 324 776),
  (96, .union 324 896),
  (47, .union 328 580),
  (182, .union 386 518),
  (18, .union 386 896),
  (164, .union 388 578),
  (75, .union 388 584),
  (6, .union 388 642),
  (201, .union 392 584),
  (260, .union 448 524),
  (40, .union 518 522),
  (23, .union 518 580),
  (18, .union 518 772),
  (1, .union 522 524),
  (13, .union 522 770),
  (112, .union 578 644),
  (207, .union 580 776),
  (263, .union 648 770),
  (38, .score 1),
  (38, .score 2),
  (38, .score 3),
  (36, .score 6),
  (38, .score 7),
  (35, .score 8),
  (33, .score 9),
  (2564, .known 1023),
  (2308, .known 1022)
]
private def tenOneBranch108_1 : LPProof 10 tenOneShape108 (shapeKnown 10 tenOneShape108) tenOneFix108_1 := .leaf tenOneCombo108_1 (by decide +kernel)
def tenOneProof108 : LPProof 10 tenOneShape108 (shapeKnown 10 tenOneShape108) [] := tenOneBranch108_1
def tenOneShape109 : OmissionShape := [(1,3), (3,0), (3,0)]
private def tenOneFix109_1 : List (ℕ × Bool) := []
private def tenOneCombo109_1 : ShapeLPCombo 10 := [
  (36, .unit 0),
  (28, .union 14 112),
  (7, .union 15 120),
  (23, .union 15 904),
  (11, .union 112 898),
  (39, .union 112 900),
  (56, .union 114 896),
  (42, .union 116 898),
  (19, .union 120 896),
  (10, .union 120 904),
  (4, .score 1),
  (6, .score 2),
  (7, .score 3),
  (10, .score 4),
  (10, .score 7),
  (364, .known 1023),
  (327, .known 1022)
]
private def tenOneBranch109_1 : LPProof 10 tenOneShape109 (shapeKnown 10 tenOneShape109) tenOneFix109_1 := .leaf tenOneCombo109_1 (by decide +kernel)
def tenOneProof109 : LPProof 10 tenOneShape109 (shapeKnown 10 tenOneShape109) [] := tenOneBranch109_1
def tenOneShape110 : OmissionShape := [(1,3), (3,3)]
private def tenOneFix110_1 : List (ℕ × Bool) := []
private def tenOneCombo110_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (1, .union 14 140),
  (20, .union 14 268),
  (8, .union 14 648),
  (10, .union 15 386),
  (3, .union 15 518),
  (11, .union 15 770),
  (9, .union 15 776),
  (11, .union 134 642),
  (10, .union 134 644),
  (8, .union 134 770),
  (1, .union 138 140),
  (8, .union 138 772),
  (18, .union 140 644),
  (21, .union 262 772),
  (9, .union 262 896),
  (9, .union 266 518),
  (3, .union 388 518),
  (17, .union 388 522),
  (22, .union 518 524),
  (6, .union 524 642),
  (6, .score 1),
  (4, .score 2),
  (7, .score 3),
  (7, .score 7),
  (7, .score 8),
  (6, .score 9),
  (378, .known 1023),
  (341, .known 1022)
]
private def tenOneBranch110_1 : LPProof 10 tenOneShape110 (shapeKnown 10 tenOneShape110) tenOneFix110_1 := .leaf tenOneCombo110_1 (by decide +kernel)
def tenOneProof110 : LPProof 10 tenOneShape110 (shapeKnown 10 tenOneShape110) [] := tenOneBranch110_1
def tenOneShape111 : OmissionShape := [(1,3), (4,2)]
private def tenOneFix111_1 : List (ℕ × Bool) := []
private def tenOneCombo111_1 : ShapeLPCombo 10 := [
  (48, .unit 0),
  (18, .union 14 1008),
  (16, .union 15 1008),
  (8, .score 1),
  (8, .score 2),
  (8, .score 3),
  (1, .score 4),
  (11, .score 8),
  (11, .score 9),
  (460, .known 1023),
  (411, .known 1022)
]
private def tenOneBranch111_1 : LPProof 10 tenOneShape111 (shapeKnown 10 tenOneShape111) tenOneFix111_1 := .leaf tenOneCombo111_1 (by decide +kernel)
def tenOneProof111 : LPProof 10 tenOneShape111 (shapeKnown 10 tenOneShape111) [] := tenOneBranch111_1

end UnionClosedBoundary.FiniteMask
