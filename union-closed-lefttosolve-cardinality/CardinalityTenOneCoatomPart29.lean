import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenOneShape116 : OmissionShape := [(1,4), (2,3)]
private def tenOneFix116_1 : List (ℕ × Bool) := []
private def tenOneCombo116_1 : ShapeLPCombo 10 := [
  (256, .unit 0),
  (132, .union 14 148),
  (168, .union 14 656),
  (14, .union 22 386),
  (250, .union 22 648),
  (41, .union 26 140),
  (52, .union 26 148),
  (207, .union 26 770),
  (135, .union 28 642),
  (166, .union 28 784),
  (23, .union 30 656),
  (202, .union 134 152),
  (8, .union 134 266),
  (36, .union 134 644),
  (246, .union 138 532),
  (36, .union 138 656),
  (23, .union 140 268),
  (217, .union 140 776),
  (238, .union 146 262),
  (8, .union 146 388),
  (62, .union 148 536),
  (18, .union 152 266),
  (39, .union 152 518),
  (23, .union 152 522),
  (8, .union 262 524),
  (256, .union 266 992),
  (259, .union 268 522),
  (39, .union 274 392),
  (207, .union 274 518),
  (106, .union 276 386),
  (70, .union 276 772),
  (70, .union 276 896),
  (246, .union 280 530),
  (36, .union 280 644),
  (93, .union 386 642),
  (14, .union 386 648),
  (220, .union 388 536),
  (21, .union 392 770),
  (158, .union 392 772),
  (47, .union 392 776),
  (228, .union 400 524),
  (47, .union 524 896),
  (62, .union 644 784),
  (93, .union 644 896),
  (36, .score 1),
  (36, .score 2),
  (31, .score 3),
  (36, .score 4),
  (39, .score 7),
  (39, .score 8),
  (39, .score 9),
  (2561, .known 1023),
  (2305, .known 1022)
]
private def tenOneBranch116_1 : LPProof 10 tenOneShape116 (shapeKnown 10 tenOneShape116) tenOneFix116_1 := .leaf tenOneCombo116_1 (by decide +kernel)
def tenOneProof116 : LPProof 10 tenOneShape116 (shapeKnown 10 tenOneShape116) [] := tenOneBranch116_1
def tenOneShape117 : OmissionShape := [(1,4), (3,2)]
private def tenOneFix117_1 : List (ℕ × Bool) := []
private def tenOneCombo117_1 : ShapeLPCombo 10 := [
  (38, .unit 0),
  (5, .union 14 28),
  (3, .union 14 268),
  (29, .union 14 276),
  (3, .union 22 274),
  (26, .union 22 280),
  (8, .union 22 536),
  (16, .union 26 266),
  (8, .union 26 530),
  (13, .union 26 992),
  (27, .union 28 274),
  (6, .union 28 992),
  (29, .union 262 992),
  (13, .union 266 268),
  (5, .union 268 518),
  (8, .union 268 532),
  (3, .union 280 518),
  (8, .union 522 524),
  (5, .score 1),
  (5, .score 2),
  (5, .score 3),
  (5, .score 4),
  (7, .score 8),
  (10, .score 9),
  (375, .known 1023),
  (338, .known 1022)
]
private def tenOneBranch117_1 : LPProof 10 tenOneShape117 (shapeKnown 10 tenOneShape117) tenOneFix117_1 := .leaf tenOneCombo117_1 (by decide +kernel)
def tenOneProof117 : LPProof 10 tenOneShape117 (shapeKnown 10 tenOneShape117) [] := tenOneBranch117_1
def tenOneShape118 : OmissionShape := [(1,4), (4,1)]
private def tenOneFix118_1 : List (ℕ × Bool) := []
private def tenOneCombo118_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (24, .union 14 22),
  (8, .union 14 992),
  (5, .union 22 992),
  (1, .union 22 994),
  (1, .union 22 996),
  (1, .union 22 1008),
  (32, .union 26 992),
  (31, .union 28 992),
  (1, .union 28 1000),
  (7, .score 1),
  (7, .score 2),
  (7, .score 3),
  (7, .score 4),
  (5, .score 5),
  (11, .score 9),
  (426, .known 1023),
  (384, .known 1022)
]
private def tenOneBranch118_1 : LPProof 10 tenOneShape118 (shapeKnown 10 tenOneShape118) tenOneFix118_1 := .leaf tenOneCombo118_1 (by decide +kernel)
def tenOneProof118 : LPProof 10 tenOneShape118 (shapeKnown 10 tenOneShape118) [] := tenOneBranch118_1
def tenOneShape119 : OmissionShape := [(1,4), (5,0)]
private def tenOneFix119_1 : List (ℕ × Bool) := []
private def tenOneCombo119_1 : ShapeLPCombo 10 := [
  (43, .unit 0),
  (24, .union 14 28),
  (5, .union 14 992),
  (4, .union 14 1000),
  (30, .union 22 992),
  (33, .union 26 992),
  (9, .union 28 992),
  (7, .score 1),
  (7, .score 2),
  (6, .score 3),
  (7, .score 4),
  (16, .score 5),
  (426, .known 1023),
  (384, .known 1022)
]
private def tenOneBranch119_1 : LPProof 10 tenOneShape119 (shapeKnown 10 tenOneShape119) tenOneFix119_1 := .leaf tenOneCombo119_1 (by decide +kernel)
def tenOneProof119 : LPProof 10 tenOneShape119 (shapeKnown 10 tenOneShape119) [] := tenOneBranch119_1

end UnionClosedBoundary.FiniteMask
