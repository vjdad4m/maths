import CardinalityElevenSixTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree22Combo2 : ShapeLPCombo 11 := [
  (11, .score 0), (8, .score 1), (25, .score 3), (17, .score 5), (16, .score 7),
  (13, .score 9), (11, .score 10), (22, .union 138 35), (34, .union 138 49), (113, .union 140 50),
  (35, .union 141 51), (58, .union 142 51), (44, .union 161 13), (108, .union 162 14), (32, .union 163 11),
  (108, .union 176 15), (17, .union 176 42), (63, .union 177 11), (42, .union 177 14), (108, .union 178 13),
  (20, .union 178 14), (109, .union 193 44), (93, .union 193 56), (9, .union 193 61), (1, .union 194 41),
  (52, .union 194 46), (29, .union 194 57), (41, .union 194 60), (16, .union 194 61), (53, .union 194 62),
  (29, .union 195 45), (16, .union 195 56), (52, .union 195 58), (85, .union 195 60), (98, .union 200 49),
  (15, .union 200 50), (35, .union 201 51), (8, .union 202 49), (50, .union 202 51), (36, .union 204 49),
  (96, .union 204 50), (32, .union 205 49), (60, .union 206 35), (7, .union 515 224), (43, .union 521 131),
  (161, .union 521 224), (105, .union 521 225), (128, .union 521 226), (27, .union 521 227), (202, .union 521 240),
  (118, .union 521 241), (146, .union 521 242), (23, .union 521 243), (84, .union 545 521), (3, .union 545 524),
  (137, .union 546 521), (65, .union 547 521), (2, .union 552 515), (13, .union 556 521), (114, .union 560 521),
  (74, .union 560 522), (8, .union 561 522), (161, .union 562 521), (68, .union 563 521), (13, .union 568 515),
  (78, .union 641 521), (44, .union 641 525), (84, .union 642 521), (70, .union 643 521), (18, .union 652 521),
  (80, .union 672 521), (89, .union 688 521), (94, .union 704 521), (13, .union 705 521), (24, .union 705 525),
  (12, .union 705 526), (167, .union 706 521), (74, .union 707 521), (1, .union 712 515), (89, .union 736 521),
  (97, .union 752 521), (38, .union 1027 137), (81, .union 1027 521), (4, .union 1033 131), (73, .union 1033 561),
  (32, .union 1034 545), (6, .union 1034 560), (46, .union 1034 561), (12, .union 1034 704), (11, .union 1035 561),
  (63, .union 1036 131), (37, .union 1036 515), (10, .union 1036 705), (85, .union 1037 705), (108, .union 1038 521),
  (3, .union 1039 521), (8, .union 1057 515), (112, .union 1057 521), (12, .union 1057 1036), (150, .union 1058 521),
  (82, .union 1059 521), (30, .union 1080 521), (136, .union 1153 521), (154, .union 1154 521), (87, .union 1155 521),
  (39, .union 1160 1027), (35, .union 1164 521), (93, .union 1184 521), (106, .union 1200 521), (211, .union 1216 521),
  (11, .union 1217 515), (9, .union 1217 1072), (141, .union 1217 1074), (184, .union 1218 521), (95, .union 1219 521),
  (35, .union 1224 1027), (106, .union 1248 521), (118, .union 1264 521), (43, .union 1537 131), (21, .union 1537 526),
  (30, .union 1537 1068), (38, .union 1537 1074), (8, .union 1537 1075), (57, .union 1538 642), (13, .union 1538 648),
  (93, .union 1538 704), (17, .union 1538 712), (55, .union 1539 521), (19, .union 1539 552), (12, .union 1539 648),
  (34, .union 1539 1064), (64, .union 1544 1072), (68, .union 1548 1073), (119, .union 1568 521), (42, .union 1569 515),
  (65, .union 1570 521), (139, .union 1584 521), (40, .union 1585 521), (32, .union 1586 1228), (22, .union 1586 1537),
  (41, .union 1664 521), (20, .union 1664 1072), (48, .union 1664 1073), (14, .union 1664 1586), (48, .union 1665 521),
  (127, .union 1666 521), (48, .union 1728 515), (63, .union 1728 521), (33, .union 1728 1072), (1, .union 1729 515),
  (12, .union 1729 1072), (34, .union 1729 1073), (168, .union 1730 521), (35, .union 1792 42), (49, .union 1792 161),
  (33, .union 1792 176), (27, .union 1792 179), (11, .union 1792 716), (81, .union 1792 1075), (68, .union 1793 35),
  (33, .union 1793 41), (36, .union 1793 194), (58, .union 1793 526), (3, .union 1794 162), (10, .union 1794 176),
  (169, .union 1794 521), (30, .union 1794 1036), (5, .union 1794 1073), (136, .union 1795 524), (68, .union 1800 1072),
  (10, .union 1804 515), (63, .union 1804 521), (139, .union 1824 521), (40, .union 1825 521), (68, .union 1826 521),
  (158, .union 1840 521), (39, .union 1841 521), (72, .union 1842 521), (144, .union 1920 521), (47, .union 1921 521),
  (75, .union 1922 521), (165, .union 1984 521), (46, .union 1985 521), (80, .union 1986 521), (1100, .known 2047),
  (775, .known 2046), (828, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983),
  (1000, .known 1791), (6546, .fixed 521 true)]

def sixTree22Node2 : ShapeUnsat 11 sixTree22Shape sixTree22Fix2 :=
  .leaf sixTree22Combo2 (lpPass_from_elevenFast sixTree22Shape (shapeKnown 11 sixTree22Shape) sixTree22Fix2
    sixTree22Combo2 sixTree22Slots sixTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree22Node2

end UnionClosedBoundary.FiniteMask
