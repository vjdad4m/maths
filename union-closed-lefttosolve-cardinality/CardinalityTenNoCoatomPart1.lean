import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def tenShape4 : OmissionShape := [(2,0), (2,0), (2,1), (2,1)]
private def tenFix4_1 : List (ℕ × Bool) := []
private def tenCombo4_1 : ShapeLPCombo 10 := [
  (60, .unit 0),
  (60, .union 15 896),
  (10, .union 67 896),
  (24, .union 67 908),
  (11, .union 76 896),
  (49, .union 112 515),
  (10, .union 112 524),
  (13, .union 112 896),
  (44, .union 112 899),
  (37, .union 115 896),
  (16, .union 524 899),
  (12, .score 0),
  (15, .score 2),
  (18, .score 6),
  (16, .score 9),
  (604, .known 1023)
]
private def tenBranch4_1 : LPProof 10 tenShape4 [1023] tenFix4_1 := .leaf tenCombo4_1 (by decide +kernel)
def tenProof4 : LPProof 10 tenShape4 [1023] [] := tenBranch4_1
def tenShape5 : OmissionShape := [(2,0), (2,0), (2,1), (3,0)]
private def tenFix5_1 : List (ℕ × Bool) := []
private def tenCombo5_1 : ShapeLPCombo 10 := [
  (63, .unit 0),
  (81, .union 15 896),
  (12, .union 67 896),
  (12, .union 76 896),
  (40, .union 112 896),
  (32, .union 112 899),
  (32, .union 112 908),
  (32, .union 899 908),
  (13, .score 0),
  (13, .score 2),
  (21, .score 6),
  (16, .score 7),
  (634, .known 1023)
]
private def tenBranch5_1 : LPProof 10 tenShape5 [1023] tenFix5_1 := .leaf tenCombo5_1 (by decide +kernel)
def tenProof5 : LPProof 10 tenShape5 [1023] [] := tenBranch5_1
def tenShape6 : OmissionShape := [(2,0), (2,0), (2,4)]
private def tenFix6_1 : List (ℕ × Bool) := []
private def tenFix6_2 : List (ℕ × Bool) := [(704,false)]
private def tenFix6_3 : List (ℕ × Bool) := [(832,false), (704,false)]
private def tenFix6_4 : List (ℕ × Bool) := [(896,false), (832,false), (704,false)]
private def tenCombo6_4 : ShapeLPCombo 10 := [
  (378, .unit 0),
  (65, .union 15 140),
  (76, .union 15 268),
  (31, .union 15 579),
  (65, .union 67 268),
  (378, .union 67 780),
  (46, .union 76 515),
  (141, .union 76 652),
  (256, .union 76 771),
  (401, .union 131 524),
  (42, .union 131 579),
  (378, .union 140 643),
  (237, .union 259 652),
  (206, .union 259 960),
  (92, .union 268 579),
  (210, .union 268 588),
  (309, .union 448 515),
  (168, .union 515 588),
  (214, .union 515 1008),
  (214, .union 524 579),
  (122, .union 524 771),
  (95, .score 0),
  (95, .score 2),
  (57, .score 6),
  (57, .score 7),
  (57, .score 8),
  (15, .score 9),
  (3782, .known 1023),
  (604, .fixed 704 false),
  (604, .fixed 832 false),
  (604, .fixed 896 false)
]
private def tenBranch6_4 : LPProof 10 tenShape6 [1023] tenFix6_4 := .leaf tenCombo6_4 (by decide +kernel)
private def tenFix6_5 : List (ℕ × Bool) := [(896,true), (832,false), (704,false)]
private def tenCombo6_5 : ShapeLPCombo 10 := [
  (21, .unit 0),
  (37, .union 15 896),
  (46, .union 67 896),
  (46, .union 76 896),
  (25, .union 79 896),
  (11, .union 131 332),
  (19, .union 131 524),
  (30, .union 140 896),
  (21, .union 195 896),
  (11, .union 204 579),
  (10, .union 204 896),
  (29, .union 259 896),
  (14, .union 268 515),
  (16, .union 268 896),
  (11, .union 323 524),
  (10, .union 323 896),
  (10, .union 332 579),
  (16, .union 448 896),
  (16, .union 515 896),
  (21, .union 588 896),
  (4, .score 0),
  (4, .score 2),
  (2, .score 6),
  (4, .score 7),
  (4, .score 8),
  (4, .score 9),
  (207, .known 1023),
  (17, .fixed 704 false),
  (17, .fixed 832 false),
  (321, .fixed 896 true)
]
private def tenBranch6_5 : LPProof 10 tenShape6 [1023] tenFix6_5 := .leaf tenCombo6_5 (by decide +kernel)
private def tenBranch6_3 : LPProof 10 tenShape6 [1023] tenFix6_3 := .split 896 tenBranch6_4 tenBranch6_5
private def tenFix6_6 : List (ℕ × Bool) := [(832,true), (704,false)]
private def tenCombo6_6 : ShapeLPCombo 10 := [
  (19, .unit 0),
  (41, .union 15 832),
  (28, .union 67 832),
  (11, .union 76 396),
  (13, .union 76 643),
  (3, .union 76 832),
  (7, .union 79 832),
  (43, .union 131 832),
  (6, .union 140 515),
  (37, .union 140 832),
  (30, .union 143 832),
  (11, .union 195 259),
  (7, .union 195 832),
  (19, .union 204 832),
  (17, .union 259 524),
  (28, .union 268 832),
  (7, .union 271 832),
  (19, .union 387 832),
  (7, .union 396 515),
  (11, .union 448 832),
  (15, .union 515 832),
  (11, .union 524 832),
  (7, .union 527 832),
  (5, .union 643 832),
  (19, .union 652 832),
  (11, .union 832 896),
  (3, .score 0),
  (3, .score 2),
  (4, .score 6),
  (2, .score 7),
  (4, .score 8),
  (4, .score 9),
  (187, .known 1023),
  (11, .fixed 704 false),
  (351, .fixed 832 true)
]
private def tenBranch6_6 : LPProof 10 tenShape6 [1023] tenFix6_6 := .leaf tenCombo6_6 (by decide +kernel)
private def tenBranch6_2 : LPProof 10 tenShape6 [1023] tenFix6_2 := .split 832 tenBranch6_3 tenBranch6_6
private def tenFix6_7 : List (ℕ × Bool) := [(704,true)]
private def tenCombo6_7 : ShapeLPCombo 10 := [
  (18, .unit 0),
  (43, .union 15 704),
  (28, .union 67 704),
  (28, .union 76 704),
  (10, .union 79 704),
  (11, .union 131 524),
  (15, .union 131 704),
  (2, .union 131 780),
  (2, .union 140 387),
  (26, .union 140 515),
  (10, .union 143 704),
  (41, .union 259 704),
  (2, .union 268 515),
  (38, .union 268 704),
  (2, .union 268 771),
  (32, .union 271 704),
  (2, .union 323 524),
  (16, .union 323 704),
  (18, .union 332 704),
  (16, .union 387 780),
  (18, .union 396 704),
  (8, .union 448 704),
  (15, .union 524 704),
  (10, .union 527 704),
  (16, .union 704 771),
  (8, .union 704 832),
  (8, .union 704 896),
  (3, .score 0),
  (3, .score 2),
  (4, .score 6),
  (4, .score 7),
  (2, .score 8),
  (4, .score 9),
  (178, .known 1023),
  (365, .fixed 704 true)
]
private def tenBranch6_7 : LPProof 10 tenShape6 [1023] tenFix6_7 := .leaf tenCombo6_7 (by decide +kernel)
private def tenBranch6_1 : LPProof 10 tenShape6 [1023] tenFix6_1 := .split 704 tenBranch6_2 tenBranch6_7
def tenProof6 : LPProof 10 tenShape6 [1023] [] := tenBranch6_1
def tenShape7 : OmissionShape := [(2,0), (2,0), (3,0), (3,0)]
private def tenFix7_1 : List (ℕ × Bool) := []
private def tenCombo7_1 : ShapeLPCombo 10 := [
  (64, .unit 0),
  (37, .union 15 112),
  (37, .union 15 896),
  (28, .union 112 896),
  (64, .union 112 899),
  (64, .union 115 896),
  (11, .score 0),
  (17, .score 2),
  (18, .score 4),
  (18, .score 7),
  (642, .known 1023)
]
private def tenBranch7_1 : LPProof 10 tenShape7 [1023] tenFix7_1 := .leaf tenCombo7_1 (by decide +kernel)
def tenProof7 : LPProof 10 tenShape7 [1023] [] := tenBranch7_1

end UnionClosedBoundary.FiniteMask
