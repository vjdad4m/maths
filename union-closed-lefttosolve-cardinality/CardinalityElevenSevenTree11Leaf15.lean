import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo15 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (5, .score 2), (5, .score 3), (26, .score 5),
  (15, .score 7), (9, .score 9), (9, .score 10), (106, .union 35 13), (57, .union 35 15),
  (23, .union 50 7), (158, .union 60 35), (33, .union 61 35), (12, .union 62 35), (89, .union 131 35),
  (56, .union 133 44), (71, .union 133 52), (27, .union 133 54), (155, .union 134 35), (51, .union 135 35),
  (155, .union 137 35), (65, .union 138 38), (49, .union 138 42), (27, .union 139 35), (221, .union 140 35),
  (10, .union 141 35), (125, .union 142 35), (9, .union 162 14), (2, .union 162 53), (49, .union 164 13),
  (28, .union 164 35), (25, .union 168 13), (52, .union 168 35), (115, .union 176 35), (85, .union 180 35),
  (85, .union 184 35), (174, .union 193 35), (11, .union 194 50), (93, .union 194 56), (173, .union 196 35),
  (9, .union 196 37), (77, .union 196 41), (19, .union 197 15), (113, .union 198 35), (15, .union 198 57),
  (234, .union 200 35), (52, .union 203 35), (263, .union 204 35), (7, .union 205 45), (155, .union 206 35),
  (85, .union 232 14), (133, .union 240 35), (92, .union 244 35), (92, .union 248 35), (127, .union 515 35),
  (174, .union 517 35), (7, .union 517 54), (28, .union 518 42), (1, .union 518 49), (5, .union 518 53),
  (11, .union 518 60), (69, .union 518 201), (68, .union 519 50), (174, .union 521 35), (19, .union 521 45),
  (24, .union 522 201), (39, .union 523 49), (20, .union 523 62), (248, .union 524 35), (10, .union 524 45),
  (42, .union 525 37), (54, .union 525 58), (37, .union 526 35), (148, .union 526 205), (13, .union 527 50),
  (8, .union 527 57), (31, .union 527 58), (42, .union 547 57), (125, .union 560 35), (11, .union 561 517),
  (11, .union 562 518), (11, .union 562 522), (133, .union 564 35), (133, .union 568 35), (92, .union 572 35),
  (15, .union 643 35), (100, .union 645 35), (100, .union 646 35), (100, .union 649 35), (100, .union 650 35),
  (185, .union 652 35), (52, .union 653 35), (52, .union 654 35), (49, .union 672 35), (49, .union 688 35),
  (70, .union 704 7), (47, .union 704 11), (113, .union 704 35), (95, .union 705 35), (72, .union 706 35),
  (8, .union 707 35), (233, .union 708 35), (111, .union 709 35), (111, .union 710 35), (233, .union 712 35),
  (111, .union 713 35), (111, .union 714 35), (215, .union 716 35), (52, .union 717 35), (52, .union 718 35),
  (47, .union 719 35), (49, .union 736 35), (107, .union 1027 35), (20, .union 1027 57), (85, .union 1029 228),
  (40, .union 1029 523), (38, .union 1029 561), (174, .union 1030 35), (40, .union 1033 63), (26, .union 1033 141),
  (11, .union 1033 161), (115, .union 1033 224), (193, .union 1034 35), (13, .union 1035 56), (33, .union 1035 202),
  (54, .union 1035 705), (258, .union 1036 35), (41, .union 1037 138), (25, .union 1037 200), (118, .union 1037 202),
  (75, .union 1038 56), (99, .union 1038 141), (10, .union 1038 142), (27, .union 1039 35), (19, .union 1039 193),
  (6, .union 1039 199), (22, .union 1059 197), (19, .union 1067 518), (40, .union 1068 13), (14, .union 1068 14),
  (30, .union 1068 1029), (153, .union 1072 35), (49, .union 1073 1031), (49, .union 1074 11), (133, .union 1076 35),
  (133, .union 1080 35), (92, .union 1084 35), (15, .union 1155 35), (100, .union 1157 35), (100, .union 1158 35),
  (100, .union 1161 35), (100, .union 1162 35), (185, .union 1164 35), (78, .union 1165 35), (62, .union 1166 35),
  (49, .union 1184 35), (49, .union 1200 35), (37, .union 1216 11), (27, .union 1216 15), (167, .union 1216 35),
  (54, .union 1217 35), (89, .union 1217 525), (117, .union 1218 35), (32, .union 1218 519), (8, .union 1219 522),
  (233, .union 1220 35), (111, .union 1221 35), (111, .union 1222 35), (233, .union 1224 35), (111, .union 1225 35),
  (111, .union 1226 35), (215, .union 1228 35), (77, .union 1229 35), (52, .union 1230 35), (22, .union 1248 11),
  (26, .union 1248 15), (48, .union 1264 35), (165, .union 1537 35), (4, .union 1538 47), (57, .union 1538 194),
  (49, .union 1538 556), (28, .union 1538 560), (27, .union 1538 562), (53, .union 1539 35), (11, .union 1539 194),
  (230, .union 1540 35), (99, .union 1541 35), (50, .union 1541 198), (94, .union 1542 195), (6, .union 1542 204),
  (48, .union 1542 752), (8, .union 1543 35), (230, .union 1544 35), (30, .union 1545 7), (42, .union 1545 35),
  (76, .union 1545 706), (57, .union 1546 35), (92, .union 1546 201), (8, .union 1547 35), (233, .union 1548 35),
  (111, .union 1549 35), (111, .union 1550 35), (69, .union 1568 14), (18, .union 1568 1030), (49, .union 1572 522),
  (49, .union 1576 518), (97, .union 1584 35), (48, .union 1588 35), (48, .union 1592 35), (165, .union 1664 35),
  (64, .union 1665 35), (64, .union 1666 35), (149, .union 1668 35), (149, .union 1672 35), (111, .union 1676 35),
  (197, .union 1728 35), (67, .union 1729 35), (125, .union 1730 35), (171, .union 1732 35), (171, .union 1736 35),
  (242, .union 1792 35), (26, .union 1792 37), (74, .union 1793 49), (78, .union 1793 53), (24, .union 1793 139),
  (21, .union 1793 194), (36, .union 1794 46), (110, .union 1794 52), (50, .union 1794 54), (1, .union 1794 142),
  (24, .union 1795 35), (43, .union 1795 197), (268, .union 1796 35), (6, .union 1796 195), (8, .union 1796 197),
  (7, .union 1797 15), (128, .union 1797 35), (36, .union 1797 556), (87, .union 1798 44), (30, .union 1798 47),
  (1, .union 1798 133), (8, .union 1798 198), (45, .union 1798 199), (282, .union 1800 35), (31, .union 1801 7),
  (115, .union 1801 35), (25, .union 1801 202), (12, .union 1802 38), (93, .union 1802 197), (8, .union 1802 202),
  (51, .union 1802 1031), (6, .union 1802 1217), (274, .union 1804 35), (122, .union 1805 35), (122, .union 1806 35),
  (44, .union 1824 14), (54, .union 1824 522), (10, .union 1828 563), (38, .union 1828 1075), (48, .union 1832 522),
  (108, .union 1840 35), (48, .union 1844 35), (48, .union 1848 35), (197, .union 1920 35), (67, .union 1921 35),
  (67, .union 1922 35), (171, .union 1924 35), (171, .union 1928 35), (230, .union 1984 35), (70, .union 1985 35),
  (70, .union 1986 35), (157, .union 1988 35), (36, .union 1988 172), (193, .union 1992 35), (1100, .known 2047),
  (689, .known 2046), (689, .known 2045), (886, .known 2043), (886, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (1000, .known 1791), (49, .fixed 545 false), (49, .fixed 546 false), (115, .fixed 548 false),
  (115, .fixed 552 false), (127, .fixed 641 false), (127, .fixed 642 false), (193, .fixed 644 false), (193, .fixed 648 false),
  (49, .fixed 1057 false), (49, .fixed 1058 false), (115, .fixed 1060 false), (115, .fixed 1064 false), (127, .fixed 1153 false),
  (127, .fixed 1154 false), (193, .fixed 1156 false), (193, .fixed 1160 false), (16587, .fixed 35 true)]

def sevenTree11Node15 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix15 :=
  .leaf sevenTree11Combo15 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix15
    sevenTree11Combo15 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node15

end UnionClosedBoundary.FiniteMask
