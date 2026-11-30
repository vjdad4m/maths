import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo9 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (9, .score 2), (9, .score 3), (27, .score 5),
  (19, .score 7), (10, .score 9), (9, .score 10), (20, .union 135 55), (53, .union 135 58),
  (20, .union 141 46), (37, .union 141 58), (25, .union 142 39), (25, .union 142 45), (13, .union 143 57),
  (39, .union 195 54), (19, .union 195 61), (74, .union 195 176), (5, .union 195 178), (107, .union 197 51),
  (24, .union 197 54), (43, .union 197 57), (50, .union 198 57), (11, .union 198 60), (9, .union 198 177),
  (102, .union 199 53), (5, .union 199 59), (86, .union 202 60), (14, .union 202 62), (4, .union 203 184),
  (30, .union 204 43), (34, .union 204 54), (12, .union 204 58), (13, .union 204 59), (6, .union 207 59),
  (74, .union 224 198), (4, .union 232 15), (41, .union 240 195), (41, .union 240 202), (177, .union 560 201),
  (106, .union 560 205), (101, .union 560 206), (9, .union 560 225), (5, .union 560 226), (118, .union 560 519),
  (112, .union 560 523), (119, .union 560 525), (125, .union 560 526), (113, .union 560 527), (26, .union 561 526),
  (26, .union 562 525), (62, .union 564 523), (4, .union 564 562), (46, .union 568 519), (5, .union 568 564),
  (86, .union 643 560), (81, .union 645 560), (77, .union 646 560), (85, .union 649 560), (81, .union 650 560),
  (76, .union 652 560), (15, .union 704 519), (9, .union 704 523), (16, .union 704 525), (22, .union 704 526),
  (15, .union 704 547), (10, .union 704 549), (14, .union 704 553), (10, .union 704 554), (24, .union 704 560),
  (57, .union 704 562), (2, .union 704 564), (133, .union 705 560), (1, .union 705 564), (29, .union 705 568),
  (86, .union 706 560), (65, .union 706 561), (7, .union 706 568), (94, .union 707 560), (153, .union 708 560),
  (88, .union 709 560), (149, .union 712 560), (9, .union 712 564), (93, .union 713 560), (88, .union 714 560),
  (6, .union 1035 550), (186, .union 1035 560), (187, .union 1037 560), (183, .union 1038 560), (124, .union 1039 560),
  (24, .union 1059 1031), (19, .union 1061 560), (15, .union 1062 560), (23, .union 1065 560), (19, .union 1066 560),
  (14, .union 1068 560), (17, .union 1072 139), (22, .union 1072 203), (105, .union 1072 1031), (98, .union 1073 15),
  (2, .union 1073 716), (20, .union 1074 139), (76, .union 1074 560), (18, .union 1075 525), (95, .union 1155 560),
  (90, .union 1157 560), (86, .union 1158 203), (94, .union 1161 560), (90, .union 1162 15), (121, .union 1539 560),
  (56, .union 1539 1076), (64, .union 1541 139), (109, .union 1541 560), (119, .union 1542 560), (8, .union 1542 1080),
  (5, .union 1542 1221), (36, .union 1542 1228), (106, .union 1543 560), (98, .union 1545 560), (78, .union 1545 1218),
  (109, .union 1546 560), (63, .union 1546 1220), (89, .union 1547 560), (22, .union 1547 1076), (121, .union 1548 560),
  (47, .union 1548 1217), (96, .union 1549 560), (9, .union 1549 1217), (100, .union 1550 560), (73, .union 1568 1218),
  (8, .union 1569 1228), (4, .union 1570 1220), (3, .union 1576 1217), (80, .union 1584 1217), (50, .union 1586 1219),
  (15, .union 1586 1220), (4, .union 1586 1227), (19, .union 1664 1164), (5, .union 1664 1165), (24, .union 1664 1221),
  (15, .union 1664 1222), (18, .union 1664 1225), (10, .union 1664 1226), (32, .union 1664 1228), (5, .union 1664 1551),
  (80, .union 1665 560), (75, .union 1666 560), (70, .union 1668 560), (75, .union 1672 560), (152, .union 1728 560),
  (86, .union 1729 560), (81, .union 1730 560), (75, .union 1732 560), (80, .union 1736 560), (159, .union 1792 560),
  (6, .union 1792 1159), (11, .union 1792 1163), (32, .union 1792 1164), (10, .union 1792 1184), (15, .union 1792 1216),
  (32, .union 1792 1221), (2, .union 1793 15), (5, .union 1793 556), (10, .union 1793 560), (1, .union 1793 570),
  (83, .union 1793 710), (36, .union 1793 716), (7, .union 1793 1078), (12, .union 1793 1082), (6, .union 1793 1084),
  (46, .union 1793 1222), (29, .union 1793 1224), (18, .union 1793 1228), (8, .union 1794 204), (17, .union 1794 560),
  (6, .union 1794 569), (35, .union 1794 1164), (28, .union 1794 1217), (33, .union 1794 1222), (36, .union 1794 1224),
  (86, .union 1794 1225), (147, .union 1795 560), (13, .union 1795 1076), (46, .union 1795 1080), (39, .union 1796 141),
  (42, .union 1796 142), (24, .union 1796 560), (3, .union 1796 672), (44, .union 1796 716), (4, .union 1796 1217),
  (89, .union 1796 1226), (24, .union 1797 198), (155, .union 1797 560), (20, .union 1797 1080), (162, .union 1798 560),
  (22, .union 1798 1080), (10, .union 1798 1216), (116, .union 1799 560), (18, .union 1800 560), (1, .union 1800 565),
  (175, .union 1800 1216), (55, .union 1800 1219), (57, .union 1801 204), (148, .union 1801 560), (15, .union 1802 204),
  (155, .union 1802 560), (12, .union 1802 1077), (17, .union 1802 1081), (122, .union 1803 560), (23, .union 1804 135),
  (163, .union 1804 560), (7, .union 1804 563), (115, .union 1805 560), (109, .union 1806 560), (80, .union 1824 1220),
  (33, .union 1840 202), (59, .union 1840 1031), (16, .union 1840 1218), (38, .union 1840 1221), (101, .union 1840 1224),
  (152, .union 1920 560), (86, .union 1921 560), (81, .union 1922 560), (75, .union 1924 560), (80, .union 1928 560),
  (189, .union 1984 560), (93, .union 1985 560), (86, .union 1986 560), (260, .union 1992 560), (1100, .known 2047),
  (832, .known 2046), (822, .known 2045), (811, .known 2043), (820, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (1000, .known 1791), (82, .fixed 545 false), (79, .fixed 546 false), (75, .fixed 548 false),
  (78, .fixed 552 false), (137, .fixed 641 false), (134, .fixed 642 false), (130, .fixed 644 false), (134, .fixed 648 false),
  (89, .fixed 1057 false), (85, .fixed 1058 false), (82, .fixed 1060 false), (85, .fixed 1064 false), (144, .fixed 1153 false),
  (141, .fixed 1154 false), (137, .fixed 1156 false), (141, .fixed 1160 false), (94, .fixed 35 false), (90, .fixed 37 false),
  (87, .fixed 38 false), (94, .fixed 41 false), (90, .fixed 42 false), (86, .fixed 44 false), (149, .fixed 131 false),
  (146, .fixed 133 false), (142, .fixed 134 false), (149, .fixed 137 false), (146, .fixed 138 false), (142, .fixed 140 false),
  (213, .fixed 515 false), (210, .fixed 517 false), (206, .fixed 518 false), (213, .fixed 521 false), (209, .fixed 522 false),
  (206, .fixed 524 false), (220, .fixed 1027 false), (216, .fixed 1029 false), (213, .fixed 1030 false), (220, .fixed 1033 false),
  (216, .fixed 1034 false), (213, .fixed 1036 false), (153, .fixed 49 false), (150, .fixed 50 false), (146, .fixed 52 false),
  (149, .fixed 56 false), (209, .fixed 193 false), (205, .fixed 194 false), (202, .fixed 196 false), (205, .fixed 200 false),
  (222, .fixed 7 false), (225, .fixed 11 false), (221, .fixed 13 false), (218, .fixed 14 false), (18, .fixed 161 false),
  (15, .fixed 162 false), (11, .fixed 164 false), (14, .fixed 168 false), (208, .fixed 1537 false), (205, .fixed 1538 false),
  (201, .fixed 1540 false), (204, .fixed 1544 false), (7933, .fixed 560 true)]

def sevenTree11Node9 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix9 :=
  .leaf sevenTree11Combo9 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix9
    sevenTree11Combo9 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node9

end UnionClosedBoundary.FiniteMask
