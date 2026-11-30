import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo7 : ShapeLPCombo 11 := [
  (9, .score 0), (4, .score 1), (4, .score 2), (18, .score 4), (19, .score 6),
  (19, .score 7), (13, .score 9), (13, .score 10), (1, .union 86 7), (10, .union 88 7),
  (1, .union 147 7), (10, .union 152 7), (59, .union 154 88), (2, .union 156 92), (7, .union 193 7),
  (159, .union 193 19), (111, .union 193 21), (105, .union 193 22), (148, .union 193 23), (111, .union 193 25),
  (164, .union 193 26), (186, .union 193 28), (95, .union 193 30), (205, .union 193 31), (11, .union 193 92),
  (48, .union 193 149), (33, .union 193 154), (56, .union 194 22), (51, .union 194 92), (51, .union 196 22),
  (57, .union 196 28), (85, .union 198 30), (11, .union 208 193), (21, .union 224 19), (79, .union 224 26),
  (38, .union 224 153), (61, .union 225 27), (20, .union 225 90), (44, .union 226 27), (33, .union 226 30),
  (47, .union 226 156), (41, .union 227 27), (124, .union 228 29), (41, .union 229 29), (29, .union 230 23),
  (45, .union 230 153), (18, .union 230 193), (1, .union 231 158), (81, .union 519 94), (65, .union 519 158),
  (57, .union 519 193), (96, .union 531 193), (96, .union 533 193), (138, .union 534 193), (58, .union 535 193),
  (180, .union 536 193), (50, .union 537 71), (85, .union 537 193), (178, .union 538 193), (106, .union 539 193),
  (178, .union 540 193), (106, .union 541 193), (158, .union 542 193), (91, .union 579 193), (91, .union 581 193),
  (82, .union 582 193), (52, .union 583 193), (49, .union 592 193), (9, .union 594 193), (48, .union 600 193),
  (47, .union 643 157), (32, .union 643 158), (11, .union 643 193), (33, .union 645 21), (46, .union 645 30),
  (11, .union 645 193), (37, .union 646 86), (44, .union 646 89), (34, .union 646 91), (18, .union 646 94),
  (52, .union 647 92), (49, .union 656 193), (9, .union 658 193), (28, .union 664 7), (21, .union 664 85),
  (13, .union 704 91), (32, .union 704 147), (4, .union 706 193), (4, .union 708 193), (43, .union 736 89),
  (22, .union 1031 90), (66, .union 1031 152), (47, .union 1031 155), (6, .union 1031 193), (96, .union 1043 193),
  (96, .union 1045 193), (138, .union 1046 193), (58, .union 1047 193), (180, .union 1048 193), (51, .union 1049 88),
  (84, .union 1049 193), (178, .union 1050 193), (106, .union 1051 193), (178, .union 1052 193), (106, .union 1053 193),
  (158, .union 1054 193), (80, .union 1091 156), (11, .union 1091 193), (26, .union 1093 21), (17, .union 1093 25),
  (37, .union 1093 154), (11, .union 1093 193), (133, .union 1094 193), (52, .union 1095 193), (49, .union 1104 193),
  (9, .union 1106 193), (15, .union 1112 7), (17, .union 1112 71), (16, .union 1112 147), (1, .union 1112 193),
  (91, .union 1155 193), (91, .union 1157 193), (27, .union 1158 85), (40, .union 1158 93), (66, .union 1158 152),
  (52, .union 1159 86), (49, .union 1168 193), (9, .union 1172 193), (48, .union 1176 193), (5, .union 1216 83),
  (4, .union 1218 193), (4, .union 1220 193), (43, .union 1248 83), (150, .union 1537 193), (183, .union 1538 193),
  (24, .union 1539 71), (73, .union 1539 193), (43, .union 1539 197), (183, .union 1540 193), (13, .union 1541 92),
  (1, .union 1541 153), (125, .union 1541 193), (181, .union 1542 193), (111, .union 1543 193), (86, .union 1552 193),
  (15, .union 1553 193), (57, .union 1554 193), (57, .union 1556 193), (97, .union 1560 193), (34, .union 1562 150),
  (25, .union 1562 1031), (56, .union 1564 150), (82, .union 1600 25), (10, .union 1601 7), (52, .union 1602 193),
  (52, .union 1604 7), (28, .union 1664 7), (55, .union 1664 193), (10, .union 1665 7), (52, .union 1666 7),
  (10, .union 1668 21), (43, .union 1668 195), (5, .union 1670 193), (213, .union 1792 193), (73, .union 1793 71),
  (78, .union 1793 135), (2, .union 1793 153), (9, .union 1793 596), (9, .union 1793 1108), (8, .union 1793 1170),
  (17, .union 1794 27), (204, .union 1794 193), (159, .union 1795 193), (221, .union 1796 193), (17, .union 1797 135),
  (142, .union 1797 193), (211, .union 1798 193), (122, .union 1799 193), (97, .union 1808 193), (16, .union 1810 519),
  (40, .union 1810 1216), (3, .union 1810 1564), (51, .union 1812 582), (8, .union 1812 1561), (107, .union 1816 193),
  (53, .union 1820 1031), (8, .union 1820 1809), (8, .union 1856 71), (46, .union 1856 135), (38, .union 1856 193),
  (1, .union 1857 29), (45, .union 1858 90), (7, .union 1858 93), (22, .union 1860 88), (31, .union 1860 135),
  (50, .union 1920 29), (41, .union 1920 90), (1, .union 1921 1170), (53, .union 1922 7), (53, .union 1924 27),
  (1100, .known 2047), (810, .known 2046), (908, .known 2045), (908, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (1000, .known 1791), (175, .fixed 67 false), (175, .fixed 69 false), (208, .fixed 70 false),
  (175, .fixed 131 false), (175, .fixed 133 false), (208, .fixed 134 false), (213, .fixed 515 false), (213, .fixed 517 false),
  (246, .fixed 518 false), (213, .fixed 1027 false), (213, .fixed 1029 false), (246, .fixed 1030 false), (79, .fixed 81 false),
  (112, .fixed 82 false), (112, .fixed 84 false), (79, .fixed 145 false), (112, .fixed 146 false), (112, .fixed 148 false),
  (116, .fixed 529 false), (149, .fixed 530 false), (149, .fixed 532 false), (116, .fixed 1041 false), (149, .fixed 1042 false),
  (149, .fixed 1044 false), (112, .fixed 577 false), (145, .fixed 578 false), (145, .fixed 580 false), (112, .fixed 641 false),
  (145, .fixed 642 false), (145, .fixed 644 false), (112, .fixed 1089 false), (145, .fixed 1090 false), (145, .fixed 1092 false),
  (112, .fixed 1153 false), (145, .fixed 1154 false), (145, .fixed 1156 false), (8170, .fixed 193 true)]

def sixTree21Node7 : ShapeUnsat 11 sixTree21Shape sixTree21Fix7 :=
  .leaf sixTree21Combo7 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix7
    sixTree21Combo7 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node7

end UnionClosedBoundary.FiniteMask
