import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape0 : OmissionShape := [(2,0), (2,0), (2,0), (2,0), (2,1)]
private def elevenFix0_1 : List (ℕ × Bool) := []
private def elevenCombo0_1 : ShapeLPCombo 11 := [
  (70, .union 15 240),
  (34, .union 15 1027),
  (1, .union 15 1840),
  (24, .union 51 204),
  (40, .union 51 1795),
  (40, .union 51 1804),
  (32, .union 60 195),
  (17, .union 60 1036),
  (46, .union 60 1792),
  (8, .union 60 1840),
  (18, .union 63 1036),
  (24, .union 63 1072),
  (8, .union 63 1216),
  (38, .union 195 1792),
  (1, .union 204 1027),
  (12, .union 204 1072),
  (33, .union 204 1840),
  (2, .union 1795 1804),
  (7, .score 0),
  (7, .score 2),
  (7, .score 4),
  (11, .score 6),
  (14, .score 10),
  (505, .known 2047)
]
private def elevenBranch0_1 : LPProof 11 elevenShape0 [2047] elevenFix0_1 := .leaf elevenCombo0_1 (by decide +kernel)
def elevenProof0 : LPProof 11 elevenShape0 [2047] [] := elevenBranch0_1
def elevenShape1 : OmissionShape := [(2,0), (2,0), (2,0), (2,0), (3,0)]
private def elevenFix1_1 : List (ℕ × Bool) := []
private def elevenCombo1_1 : ShapeLPCombo 11 := [
  (46, .union 15 1792),
  (50, .union 15 1840),
  (46, .union 51 204),
  (50, .union 51 1792),
  (89, .union 60 195),
  (7, .union 60 1792),
  (7, .union 195 1792),
  (50, .union 204 1984),
  (10, .score 0),
  (10, .score 2),
  (10, .score 4),
  (10, .score 6),
  (15, .score 8),
  (599, .known 2047)
]
private def elevenBranch1_1 : LPProof 11 elevenShape1 [2047] elevenFix1_1 := .leaf elevenCombo1_1 (by decide +kernel)
def elevenProof1 : LPProof 11 elevenShape1 [2047] [] := elevenBranch1_1
def elevenShape2 : OmissionShape := [(2,0), (2,0), (2,0), (2,3)]
private def elevenFix2_1 : List (ℕ × Bool) := []
private def elevenFix2_2 : List (ℕ × Bool) := [(304,false)]
private def elevenFix2_3 : List (ℕ × Bool) := [(524,false), (304,false)]
private def elevenFix2_4 : List (ℕ × Bool) := [(560,false), (524,false), (304,false)]
private def elevenFix2_5 : List (ℕ × Bool) := [(259,false), (560,false), (524,false), (304,false)]
private def elevenFix2_6 : List (ℕ × Bool) := [(1072,false), (259,false), (560,false), (524,false), (304,false)]
private def elevenCombo2_6 : ShapeLPCombo 11 := [
  (3100, .unit 0),
  (1033, .union 15 51),
  (2630, .union 15 1792),
  (2231, .union 51 60),
  (399, .union 51 1984),
  (1433, .union 60 1283),
  (564, .union 268 515),
  (1785, .union 268 771),
  (2818, .union 268 1539),
  (3640, .union 515 1036),
  (963, .union 515 1584),
  (1033, .union 771 1792),
  (845, .union 780 1792),
  (1973, .union 780 1984),
  (188, .union 816 1036),
  (2630, .union 816 1292),
  (1667, .union 1027 1328),
  (1527, .union 1027 1548),
  (1973, .union 1027 1984),
  (1339, .union 1036 1283),
  (47, .union 1283 1328),
  (188, .union 1292 1548),
  (1104, .union 1328 1548),
  (1855, .union 1584 1984),
  (658, .score 0),
  (658, .score 2),
  (658, .score 4),
  (376, .score 8),
  (376, .score 9),
  (376, .score 10),
  (34101, .known 2047),
  (5167, .fixed 304 false),
  (5167, .fixed 524 false),
  (5167, .fixed 560 false),
  (5167, .fixed 259 false),
  (5167, .fixed 1072 false)
]
private def elevenBranch2_6 : LPProof 11 elevenShape2 [2047] elevenFix2_6 := .leaf elevenCombo2_6 (by decide +kernel)
private def elevenFix2_7 : List (ℕ × Bool) := [(1072,true), (259,false), (560,false), (524,false), (304,false)]
private def elevenCombo2_7 : ShapeLPCombo 11 := [
  (12, .unit 0),
  (32, .union 15 1072),
  (11, .union 51 1072),
  (11, .union 60 1072),
  (30, .union 268 1072),
  (2, .union 268 1539),
  (28, .union 271 1072),
  (3, .union 307 1072),
  (3, .union 316 1072),
  (32, .union 515 1072),
  (28, .union 527 1072),
  (3, .union 563 1072),
  (3, .union 572 1072),
  (32, .union 771 1072),
  (32, .union 780 1072),
  (21, .union 783 1072),
  (11, .union 816 1072),
  (14, .union 1027 1072),
  (14, .union 1036 1072),
  (9, .union 1072 1283),
  (9, .union 1072 1292),
  (6, .union 1072 1539),
  (9, .union 1072 1548),
  (14, .union 1072 1792),
  (18, .union 1072 1984),
  (2, .score 0),
  (2, .score 2),
  (4, .score 4),
  (1, .score 8),
  (1, .score 9),
  (3, .score 10),
  (135, .known 2047),
  (16, .fixed 304 false),
  (32, .fixed 524 false),
  (16, .fixed 560 false),
  (32, .fixed 259 false),
  (373, .fixed 1072 true)
]
private def elevenBranch2_7 : LPProof 11 elevenShape2 [2047] elevenFix2_7 := .leaf elevenCombo2_7 (by decide +kernel)
private def elevenBranch2_5 : LPProof 11 elevenShape2 [2047] elevenFix2_5 := .split 1072 elevenBranch2_6 elevenBranch2_7
private def elevenFix2_8 : List (ℕ × Bool) := [(259,true), (560,false), (524,false), (304,false)]
private def elevenCombo2_8 : ShapeLPCombo 11 := [
  (12, .unit 0),
  (10, .union 15 259),
  (11, .union 51 259),
  (33, .union 60 259),
  (13, .union 259 268),
  (4, .union 259 316),
  (12, .union 259 515),
  (2, .union 259 527),
  (3, .union 259 563),
  (30, .union 259 572),
  (10, .union 259 780),
  (11, .union 259 816),
  (13, .union 259 1027),
  (30, .union 259 1036),
  (31, .union 259 1072),
  (1, .union 259 1075),
  (28, .union 259 1084),
  (9, .union 259 1292),
  (10, .union 259 1328),
  (7, .union 259 1539),
  (29, .union 259 1548),
  (30, .union 259 1584),
  (20, .union 259 1596),
  (13, .union 259 1792),
  (1, .union 259 1840),
  (17, .union 259 1984),
  (3, .union 268 515),
  (4, .score 0),
  (2, .score 2),
  (1, .score 4),
  (3, .score 8),
  (1, .score 9),
  (1, .score 10),
  (134, .known 2047),
  (16, .fixed 304 false),
  (32, .fixed 524 false),
  (32, .fixed 560 false),
  (381, .fixed 259 true)
]
private def elevenBranch2_8 : LPProof 11 elevenShape2 [2047] elevenFix2_8 := .leaf elevenCombo2_8 (by decide +kernel)
private def elevenBranch2_4 : LPProof 11 elevenShape2 [2047] elevenFix2_4 := .split 259 elevenBranch2_5 elevenBranch2_8
private def elevenFix2_9 : List (ℕ × Bool) := [(560,true), (524,false), (304,false)]
private def elevenCombo2_9 : ShapeLPCombo 11 := [
  (11, .unit 0),
  (31, .union 15 560),
  (9, .union 51 560),
  (10, .union 60 560),
  (29, .union 259 560),
  (30, .union 268 560),
  (28, .union 271 560),
  (1, .union 307 560),
  (1, .union 316 1036),
  (14, .union 515 560),
  (4, .union 527 560),
  (9, .union 560 771),
  (9, .union 560 780),
  (29, .union 560 1027),
  (29, .union 560 1036),
  (28, .union 560 1039),
  (13, .union 560 1072),
  (1, .union 560 1075),
  (29, .union 560 1283),
  (29, .union 560 1292),
  (21, .union 560 1295),
  (7, .union 560 1328),
  (9, .union 560 1539),
  (10, .union 560 1548),
  (13, .union 560 1792),
  (1, .union 560 1795),
  (2, .union 560 1804),
  (17, .union 560 1984),
  (1, .union 780 1084),
  (1, .score 0),
  (1, .score 2),
  (4, .score 4),
  (1, .score 8),
  (3, .score 9),
  (1, .score 10),
  (125, .known 2047),
  (13, .fixed 304 false),
  (15, .fixed 524 false),
  (413, .fixed 560 true)
]
private def elevenBranch2_9 : LPProof 11 elevenShape2 [2047] elevenFix2_9 := .leaf elevenCombo2_9 (by decide +kernel)
private def elevenBranch2_3 : LPProof 11 elevenShape2 [2047] elevenFix2_3 := .split 560 elevenBranch2_4 elevenBranch2_9
private def elevenFix2_10 : List (ℕ × Bool) := [(524,true), (304,false)]
private def elevenCombo2_10 : ShapeLPCombo 11 := [
  (11, .unit 0),
  (10, .union 15 524),
  (32, .union 51 524),
  (10, .union 60 524),
  (30, .union 259 524),
  (13, .union 268 524),
  (1, .union 271 524),
  (1, .union 271 1084),
  (29, .union 307 524),
  (3, .union 316 524),
  (13, .union 515 524),
  (13, .union 524 560),
  (3, .union 524 563),
  (8, .union 524 771),
  (9, .union 524 816),
  (30, .union 524 1027),
  (13, .union 524 1036),
  (2, .union 524 1039),
  (30, .union 524 1072),
  (28, .union 524 1075),
  (1, .union 524 1084),
  (29, .union 524 1283),
  (8, .union 524 1292),
  (30, .union 524 1328),
  (23, .union 524 1331),
  (8, .union 524 1539),
  (8, .union 524 1584),
  (12, .union 524 1792),
  (15, .union 524 1984),
  (1, .score 0),
  (4, .score 2),
  (1, .score 4),
  (1, .score 8),
  (3, .score 9),
  (1, .score 10),
  (123, .known 2047),
  (30, .fixed 304 false),
  (413, .fixed 524 true)
]
private def elevenBranch2_10 : LPProof 11 elevenShape2 [2047] elevenFix2_10 := .leaf elevenCombo2_10 (by decide +kernel)
private def elevenBranch2_2 : LPProof 11 elevenShape2 [2047] elevenFix2_2 := .split 524 elevenBranch2_3 elevenBranch2_10
private def elevenFix2_11 : List (ℕ × Bool) := [(304,true)]
private def elevenCombo2_11 : ShapeLPCombo 11 := [
  (11, .unit 0),
  (31, .union 15 304),
  (10, .union 51 304),
  (10, .union 60 304),
  (13, .union 259 304),
  (13, .union 268 304),
  (3, .union 271 304),
  (29, .union 304 515),
  (28, .union 304 524),
  (28, .union 304 527),
  (13, .union 304 560),
  (2, .union 304 563),
  (2, .union 304 572),
  (7, .union 304 771),
  (8, .union 304 780),
  (29, .union 304 1027),
  (29, .union 304 1036),
  (28, .union 304 1039),
  (13, .union 304 1072),
  (2, .union 304 1075),
  (2, .union 304 1084),
  (7, .union 304 1283),
  (7, .union 304 1292),
  (29, .union 304 1539),
  (29, .union 304 1548),
  (22, .union 304 1551),
  (8, .union 304 1584),
  (11, .union 304 1792),
  (15, .union 304 1984),
  (1, .union 524 771),
  (1, .union 1283 1292),
  (1, .score 0),
  (1, .score 2),
  (4, .score 4),
  (3, .score 8),
  (1, .score 9),
  (1, .score 10),
  (120, .known 2047),
  (429, .fixed 304 true)
]
private def elevenBranch2_11 : LPProof 11 elevenShape2 [2047] elevenFix2_11 := .leaf elevenCombo2_11 (by decide +kernel)
private def elevenBranch2_1 : LPProof 11 elevenShape2 [2047] elevenFix2_1 := .split 304 elevenBranch2_2 elevenBranch2_11
def elevenProof2 : LPProof 11 elevenShape2 [2047] [] := elevenBranch2_1
def elevenShape3 : OmissionShape := [(2,0), (2,0), (2,0), (3,2)]
private def elevenFix3_1 : List (ℕ × Bool) := []
private def elevenCombo3_1 : ShapeLPCombo 11 := [
  (4, .union 15 51),
  (4, .union 15 515),
  (1, .union 15 1984),
  (4, .union 51 560),
  (2, .union 60 1027),
  (3, .union 60 1072),
  (3, .union 515 1072),
  (5, .union 524 1027),
  (1, .union 560 1036),
  (2, .union 1027 1984),
  (7, .union 1036 1984),
  (1, .score 0),
  (1, .score 2),
  (1, .score 4),
  (1, .score 9),
  (1, .score 10),
  (59, .known 2047)
]
private def elevenBranch3_1 : LPProof 11 elevenShape3 [2047] elevenFix3_1 := .leaf elevenCombo3_1 (by decide +kernel)
def elevenProof3 : LPProof 11 elevenShape3 [2047] [] := elevenBranch3_1

end UnionClosedBoundary.FiniteMask
