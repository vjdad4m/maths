import CardinalityFiniteOmissionLPProof

namespace UnionClosedBoundary.FiniteMask
open NineMask (OmissionShape)
set_option maxHeartbeats 0
set_option maxRecDepth 40000

def elevenShape20 : OmissionShape := [(2,0), (2,1), (2,4)]
private def elevenFix20_1 : List (ℕ × Bool) := []
private def elevenFix20_2 : List (ℕ × Bool) := [(896,false)]
private def elevenFix20_3 : List (ℕ × Bool) := [(259,false), (896,false)]
private def elevenFix20_4 : List (ℕ × Bool) := [(1408,false), (259,false), (896,false)]
private def elevenFix20_5 : List (ℕ × Bool) := [(1664,false), (1408,false), (259,false), (896,false)]
private def elevenCombo20_5 : ShapeLPCombo 11 := [
  (331, .unit 0),
  (60, .union 19 1920),
  (352, .union 28 1027),
  (222, .union 28 1283),
  (37, .union 131 156),
  (241, .union 131 1052),
  (52, .union 131 1283),
  (93, .union 131 1539),
  (111, .union 131 1792),
  (7, .union 131 1920),
  (58, .union 156 515),
  (249, .union 156 643),
  (335, .union 284 387),
  (42, .union 284 1792),
  (60, .union 400 1920),
  (344, .union 515 540),
  (60, .union 515 784),
  (79, .union 515 2016),
  (52, .union 643 771),
  (34, .union 656 1792),
  (283, .union 771 2016),
  (103, .union 1027 1052),
  (34, .union 1027 1552),
  (52, .union 1027 1792),
  (301, .union 1155 1792),
  (34, .union 1168 1539),
  (60, .union 1283 1296),
  (174, .union 1539 1920),
  (73, .score 0),
  (107, .score 4),
  (39, .score 7),
  (35, .score 8),
  (39, .score 9),
  (39, .score 10),
  (3644, .known 2047),
  (541, .fixed 896 false),
  (567, .fixed 259 false),
  (541, .fixed 1408 false),
  (515, .fixed 1664 false)
]
private def elevenBranch20_5 : LPProof 11 elevenShape20 [2047] elevenFix20_5 := .leaf elevenCombo20_5 (by decide +kernel)
private def elevenFix20_6 : List (ℕ × Bool) := [(1664,true), (1408,false), (259,false), (896,false)]
private def elevenCombo20_6 : ShapeLPCombo 11 := [
  (17, .unit 0),
  (19, .union 19 1664),
  (3, .union 28 131),
  (15, .union 28 515),
  (21, .union 28 1664),
  (25, .union 31 1664),
  (4, .union 131 771),
  (4, .union 131 1283),
  (20, .union 131 1664),
  (27, .union 156 1664),
  (12, .union 275 1664),
  (39, .union 284 1664),
  (13, .union 287 1664),
  (6, .union 387 540),
  (22, .union 387 1664),
  (15, .union 400 1664),
  (19, .union 412 1664),
  (10, .union 515 1792),
  (5, .union 540 1027),
  (5, .union 540 1155),
  (2, .union 540 1664),
  (1, .union 540 1792),
  (8, .union 643 1664),
  (4, .union 771 1027),
  (11, .union 771 1664),
  (9, .union 784 1664),
  (9, .union 796 1664),
  (15, .union 1027 1052),
  (4, .union 1052 1155),
  (16, .union 1283 1664),
  (9, .union 1296 1664),
  (9, .union 1308 1664),
  (5, .union 1664 1792),
  (3, .score 0),
  (4, .score 4),
  (2, .score 7),
  (1, .score 8),
  (3, .score 9),
  (3, .score 10),
  (190, .known 2047),
  (22, .fixed 896 false),
  (40, .fixed 259 false),
  (22, .fixed 1408 false),
  (304, .fixed 1664 true)
]
private def elevenBranch20_6 : LPProof 11 elevenShape20 [2047] elevenFix20_6 := .leaf elevenCombo20_6 (by decide +kernel)
private def elevenBranch20_4 : LPProof 11 elevenShape20 [2047] elevenFix20_4 := .split 1664 elevenBranch20_5 elevenBranch20_6
private def elevenFix20_7 : List (ℕ × Bool) := [(1408,true), (259,false), (896,false)]
private def elevenCombo20_7 : ShapeLPCombo 11 := [
  (17, .unit 0),
  (22, .union 19 1408),
  (42, .union 28 1408),
  (30, .union 31 1408),
  (24, .union 131 284),
  (2, .union 131 1408),
  (5, .union 156 771),
  (6, .union 156 1052),
  (1, .union 156 1539),
  (13, .union 156 1664),
  (3, .union 275 1408),
  (3, .union 284 1408),
  (4, .union 387 515),
  (4, .union 387 1408),
  (3, .union 400 1408),
  (33, .union 515 1408),
  (13, .union 531 1408),
  (38, .union 540 1408),
  (15, .union 543 1408),
  (4, .union 643 1408),
  (15, .union 643 1539),
  (11, .union 656 1408),
  (13, .union 668 1408),
  (16, .union 771 1408),
  (13, .union 784 1408),
  (16, .union 796 1408),
  (9, .union 1027 1052),
  (14, .union 1027 1408),
  (5, .union 1052 1792),
  (2, .union 1155 1408),
  (5, .union 1283 1408),
  (8, .union 1408 1552),
  (8, .union 1408 1564),
  (9, .union 1408 1792),
  (3, .score 0),
  (4, .score 4),
  (3, .score 7),
  (3, .score 8),
  (1, .score 9),
  (3, .score 10),
  (183, .known 2047),
  (18, .fixed 896 false),
  (29, .fixed 259 false),
  (325, .fixed 1408 true)
]
private def elevenBranch20_7 : LPProof 11 elevenShape20 [2047] elevenFix20_7 := .leaf elevenCombo20_7 (by decide +kernel)
private def elevenBranch20_3 : LPProof 11 elevenShape20 [2047] elevenFix20_3 := .split 1408 elevenBranch20_4 elevenBranch20_7
private def elevenFix20_8 : List (ℕ × Bool) := [(259,true), (896,false)]
private def elevenCombo20_8 : ShapeLPCombo 11 := [
  (10, .unit 0),
  (2, .union 19 259),
  (25, .union 28 259),
  (2, .union 28 515),
  (1, .union 31 259),
  (11, .union 131 259),
  (27, .union 156 259),
  (9, .union 259 284),
  (3, .union 259 400),
  (2, .union 259 412),
  (10, .union 259 515),
  (28, .union 259 540),
  (7, .union 259 643),
  (18, .union 259 656),
  (25, .union 259 668),
  (4, .union 259 784),
  (4, .union 259 796),
  (11, .union 259 1027),
  (27, .union 259 1052),
  (6, .union 259 1155),
  (17, .union 259 1168),
  (24, .union 259 1180),
  (3, .union 259 1296),
  (2, .union 259 1308),
  (12, .union 259 1408),
  (7, .union 259 1539),
  (18, .union 259 1552),
  (25, .union 259 1564),
  (27, .union 259 1664),
  (15, .union 259 1680),
  (19, .union 259 1692),
  (13, .union 259 1792),
  (9, .union 259 1920),
  (11, .union 259 2016),
  (4, .score 0),
  (2, .score 4),
  (1, .score 7),
  (3, .score 8),
  (1, .score 9),
  (1, .score 10),
  (113, .known 2047),
  (13, .fixed 896 false),
  (427, .fixed 259 true)
]
private def elevenBranch20_8 : LPProof 11 elevenShape20 [2047] elevenFix20_8 := .leaf elevenCombo20_8 (by decide +kernel)
private def elevenBranch20_2 : LPProof 11 elevenShape20 [2047] elevenFix20_2 := .split 259 elevenBranch20_3 elevenBranch20_8
private def elevenFix20_9 : List (ℕ × Bool) := [(896,true)]
private def elevenCombo20_9 : ShapeLPCombo 11 := [
  (130, .unit 0),
  (255, .union 19 896),
  (29, .union 28 387),
  (29, .union 28 771),
  (183, .union 28 896),
  (9, .union 28 1283),
  (120, .union 28 1539),
  (364, .union 31 896),
  (193, .union 131 896),
  (29, .union 131 1539),
  (72, .union 147 896),
  (148, .union 156 515),
  (37, .union 156 540),
  (34, .union 156 896),
  (75, .union 159 896),
  (145, .union 259 540),
  (77, .union 259 896),
  (72, .union 275 896),
  (37, .union 284 540),
  (182, .union 284 896),
  (75, .union 287 896),
  (74, .union 515 1283),
  (72, .union 531 896),
  (75, .union 543 896),
  (29, .union 643 1155),
  (315, .union 896 1027),
  (192, .union 896 1043),
  (339, .union 896 1052),
  (248, .union 896 1055),
  (120, .union 896 1155),
  (93, .union 896 1168),
  (109, .union 896 1180),
  (65, .union 896 1283),
  (93, .union 896 1296),
  (109, .union 896 1308),
  (60, .union 896 1408),
  (93, .union 896 1552),
  (109, .union 896 1564),
  (60, .union 896 1664),
  (60, .union 896 1792),
  (16, .score 0),
  (22, .score 4),
  (26, .score 7),
  (26, .score 8),
  (26, .score 9),
  (13, .score 10),
  (1432, .known 2047),
  (3827, .fixed 896 true)
]
private def elevenBranch20_9 : LPProof 11 elevenShape20 [2047] elevenFix20_9 := .leaf elevenCombo20_9 (by decide +kernel)
private def elevenBranch20_1 : LPProof 11 elevenShape20 [2047] elevenFix20_1 := .split 896 elevenBranch20_2 elevenBranch20_9
def elevenProof20 : LPProof 11 elevenShape20 [2047] [] := elevenBranch20_1
def elevenShape21 : OmissionShape := [(2,0), (2,1), (3,0), (3,0)]
private def elevenFix21_1 : List (ℕ × Bool) := []
private def elevenCombo21_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (3, .score 4),
  (2, .score 5),
  (2, .score 8),
  (92, .known 2047)
]
private def elevenBranch21_1 : LPProof 11 elevenShape21 [2047] elevenFix21_1 := .leaf elevenCombo21_1 (by decide +kernel)
def elevenProof21 : LPProof 11 elevenShape21 [2047] [] := elevenBranch21_1
def elevenShape22 : OmissionShape := [(2,0), (2,1), (3,3)]
private def elevenFix22_1 : List (ℕ × Bool) := []
private def elevenCombo22_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (2, .score 4),
  (1, .score 8),
  (1, .score 9),
  (1, .score 10),
  (92, .known 2047)
]
private def elevenBranch22_1 : LPProof 11 elevenShape22 [2047] elevenFix22_1 := .leaf elevenCombo22_1 (by decide +kernel)
def elevenProof22 : LPProof 11 elevenShape22 [2047] [] := elevenBranch22_1
def elevenShape23 : OmissionShape := [(2,0), (2,1), (4,2)]
private def elevenFix23_1 : List (ℕ × Bool) := []
private def elevenCombo23_1 : ShapeLPCombo 11 := [
  (2, .score 0),
  (3, .score 4),
  (2, .score 9),
  (2, .score 10),
  (92, .known 2047)
]
private def elevenBranch23_1 : LPProof 11 elevenShape23 [2047] elevenFix23_1 := .leaf elevenCombo23_1 (by decide +kernel)
def elevenProof23 : LPProof 11 elevenShape23 [2047] [] := elevenBranch23_1

end UnionClosedBoundary.FiniteMask
