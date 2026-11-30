import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo12 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (12, .score 2), (6, .score 3), (20, .score 5),
  (18, .score 7), (12, .score 9), (11, .score 10), (69, .union 57 7), (18, .union 135 39),
  (18, .union 135 46), (46, .union 139 61), (85, .union 141 57), (36, .union 142 46), (17, .union 142 57),
  (24, .union 142 61), (57, .union 161 7), (57, .union 162 7), (53, .union 164 7), (95, .union 168 7),
  (9, .union 170 7), (134, .union 176 7), (60, .union 177 13), (60, .union 178 7), (36, .union 180 7),
  (1, .union 180 15), (16, .union 180 45), (108, .union 184 7), (6, .union 197 53), (115, .union 197 54),
  (14, .union 197 59), (12, .union 198 59), (123, .union 198 60), (4, .union 199 43), (111, .union 202 53),
  (9, .union 202 58), (70, .union 202 62), (84, .union 203 7), (123, .union 204 51), (34, .union 204 59),
  (42, .union 207 60), (134, .union 224 7), (60, .union 225 11), (42, .union 226 7), (17, .union 226 11),
  (53, .union 228 7), (63, .union 232 14), (45, .union 232 15), (158, .union 240 7), (54, .union 519 244),
  (62, .union 523 242), (109, .union 525 248), (56, .union 526 241), (6, .union 527 241), (11, .union 527 248),
  (15, .union 547 7), (9, .union 549 7), (63, .union 553 7), (63, .union 554 7), (151, .union 560 7),
  (11, .union 560 11), (14, .union 560 13), (10, .union 561 525), (83, .union 561 526), (62, .union 562 523),
  (21, .union 562 527), (82, .union 564 14), (162, .union 568 7), (16, .union 569 201), (34, .union 643 7),
  (28, .union 645 7), (28, .union 646 7), (82, .union 649 7), (60, .union 650 7), (19, .union 650 11),
  (2, .union 650 523), (56, .union 652 7), (20, .union 652 525), (46, .union 704 11), (37, .union 704 13),
  (55, .union 704 14), (21, .union 704 561), (5, .union 704 564), (125, .union 706 7), (8, .union 706 564),
  (30, .union 707 562), (18, .union 708 205), (180, .union 712 7), (55, .union 713 7), (100, .union 1031 201),
  (8, .union 1035 563), (37, .union 1035 708), (28, .union 1035 714), (81, .union 1035 716), (9, .union 1037 550),
  (50, .union 1037 569), (66, .union 1037 570), (23, .union 1037 710), (7, .union 1038 142), (99, .union 1038 195),
  (42, .union 1038 206), (11, .union 1039 55), (21, .union 1039 195), (17, .union 1039 556), (24, .union 1059 7),
  (67, .union 1061 7), (18, .union 1062 7), (72, .union 1065 7), (72, .union 1066 7), (66, .union 1068 7),
  (138, .union 1072 7), (8, .union 1072 43), (37, .union 1072 519), (52, .union 1073 11), (71, .union 1073 15),
  (92, .union 1074 13), (31, .union 1074 15), (19, .union 1075 523), (32, .union 1080 201), (40, .union 1155 7),
  (3, .union 1155 11), (10, .union 1157 7), (3, .union 1157 14), (14, .union 1157 572), (37, .union 1158 7),
  (91, .union 1161 7), (91, .union 1162 7), (33, .union 1226 201), (40, .union 1537 556), (50, .union 1537 672),
  (56, .union 1537 1080), (17, .union 1537 1081), (1, .union 1538 572), (46, .union 1538 1164), (57, .union 1538 1184),
  (60, .union 1538 1200), (26, .union 1539 1082), (10, .union 1539 1157), (62, .union 1539 1264), (28, .union 1540 572),
  (76, .union 1540 1217), (54, .union 1540 1218), (2, .union 1541 54), (26, .union 1541 704), (51, .union 1542 752),
  (40, .union 1542 1224), (14, .union 1544 1082), (39, .union 1544 1164), (46, .union 1544 1217), (46, .union 1544 1218),
  (55, .union 1544 1220), (117, .union 1545 1076), (29, .union 1545 1226), (16, .union 1546 206), (34, .union 1546 1221),
  (34, .union 1546 1222), (62, .union 1546 1228), (29, .union 1547 7), (17, .union 1547 1218), (11, .union 1548 1077),
  (3, .union 1548 1078), (24, .union 1548 1218), (100, .union 1548 1225), (38, .union 1549 7), (38, .union 1550 7),
  (100, .union 1568 7), (15, .union 1569 7), (15, .union 1570 7), (9, .union 1572 7), (63, .union 1576 7),
  (114, .union 1584 7), (8, .union 1586 7), (66, .union 1592 7), (23, .union 1664 709), (28, .union 1664 1219),
  (63, .union 1664 1541), (34, .union 1665 7), (34, .union 1666 7), (28, .union 1668 7), (82, .union 1672 7),
  (132, .union 1728 7), (30, .union 1729 7), (30, .union 1730 7), (23, .union 1732 7), (89, .union 1736 7),
  (33, .union 1792 7), (11, .union 1792 46), (17, .union 1792 59), (26, .union 1792 204), (45, .union 1792 1081),
  (38, .union 1792 1082), (38, .union 1792 1226), (30, .union 1792 1228), (60, .union 1793 43), (16, .union 1793 203),
  (15, .union 1793 206), (47, .union 1793 1080), (58, .union 1793 1084), (54, .union 1794 58), (29, .union 1794 199),
  (56, .union 1794 708), (34, .union 1794 713), (23, .union 1794 714), (108, .union 1795 58), (132, .union 1796 705),
  (38, .union 1796 714), (19, .union 1796 1217), (12, .union 1797 1084), (88, .union 1797 1224), (40, .union 1798 1216),
  (60, .union 1798 1248), (178, .union 1800 7), (15, .union 1800 708), (50, .union 1800 736), (13, .union 1801 564),
  (13, .union 1801 1219), (80, .union 1801 1220), (61, .union 1801 1224), (116, .union 1802 7), (50, .union 1802 45),
  (45, .union 1803 139), (74, .union 1804 205), (19, .union 1804 206), (50, .union 1804 688), (15, .union 1804 1081),
  (21, .union 1805 195), (15, .union 1805 572), (36, .union 1806 1080), (157, .union 1807 1216), (8, .union 1807 1585),
  (114, .union 1824 7), (8, .union 1825 1078), (8, .union 1826 201), (66, .union 1832 7), (128, .union 1840 7),
  (132, .union 1920 7), (30, .union 1921 7), (30, .union 1922 7), (23, .union 1924 7), (89, .union 1928 7),
  (151, .union 1984 7), (27, .union 1985 7), (27, .union 1986 7), (96, .union 1992 7), (1100, .known 2047),
  (770, .known 2046), (770, .known 2045), (756, .known 2043), (882, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (1000, .known 1791), (100, .fixed 545 false), (100, .fixed 546 false), (95, .fixed 548 false),
  (137, .fixed 552 false), (114, .fixed 641 false), (114, .fixed 642 false), (109, .fixed 644 false), (151, .fixed 648 false),
  (107, .fixed 1057 false), (107, .fixed 1058 false), (102, .fixed 1060 false), (144, .fixed 1064 false), (121, .fixed 1153 false),
  (121, .fixed 1154 false), (116, .fixed 1156 false), (158, .fixed 1160 false), (107, .fixed 35 false), (102, .fixed 37 false),
  (102, .fixed 38 false), (144, .fixed 41 false), (144, .fixed 42 false), (139, .fixed 44 false), (121, .fixed 131 false),
  (116, .fixed 133 false), (116, .fixed 134 false), (158, .fixed 137 false), (158, .fixed 138 false), (153, .fixed 140 false),
  (163, .fixed 515 false), (158, .fixed 517 false), (158, .fixed 518 false), (201, .fixed 521 false), (201, .fixed 522 false),
  (196, .fixed 524 false), (170, .fixed 1027 false), (165, .fixed 1029 false), (165, .fixed 1030 false), (208, .fixed 1033 false),
  (208, .fixed 1034 false), (203, .fixed 1036 false), (183, .fixed 49 false), (183, .fixed 50 false), (178, .fixed 52 false),
  (221, .fixed 56 false), (198, .fixed 193 false), (198, .fixed 194 false), (193, .fixed 196 false), (235, .fixed 200 false),
  (5039, .fixed 7 true)]

def sevenTree11Node12 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix12 :=
  .leaf sevenTree11Combo12 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix12
    sevenTree11Combo12 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node12

end UnionClosedBoundary.FiniteMask
