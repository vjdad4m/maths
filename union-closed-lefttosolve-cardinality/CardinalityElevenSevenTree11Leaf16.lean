import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo16 : ShapeLPCombo 11 := [
  (11, .score 0), (5, .score 1), (5, .score 2), (5, .score 3), (30, .score 5),
  (14, .score 7), (23, .score 9), (5, .score 10), (95, .union 49 38), (6, .union 50 39),
  (21, .union 137 42), (13, .union 161 43), (21, .union 162 41), (48, .union 193 41), (42, .union 195 15),
  (66, .union 197 37), (2, .union 199 42), (88, .union 200 15), (2, .union 200 45), (2, .union 204 43),
  (57, .union 232 15), (48, .union 519 195), (2, .union 519 203), (25, .union 525 197), (222, .union 545 7),
  (236, .union 545 11), (225, .union 545 13), (288, .union 545 14), (77, .union 545 35), (11, .union 545 37),
  (8, .union 545 41), (139, .union 545 54), (136, .union 545 55), (85, .union 545 57), (139, .union 545 58),
  (34, .union 545 59), (139, .union 545 60), (34, .union 545 61), (100, .union 545 62), (183, .union 545 131),
  (183, .union 545 133), (225, .union 545 134), (173, .union 545 135), (162, .union 545 137), (225, .union 545 138),
  (173, .union 545 139), (225, .union 545 140), (173, .union 545 141), (227, .union 545 142), (142, .union 545 143),
  (34, .union 545 162), (34, .union 545 164), (56, .union 545 168), (93, .union 545 176), (3, .union 545 177),
  (57, .union 545 178), (57, .union 545 180), (57, .union 545 184), (172, .union 545 193), (262, .union 545 194),
  (130, .union 545 195), (262, .union 545 196), (130, .union 545 197), (275, .union 545 198), (199, .union 545 199),
  (172, .union 545 200), (221, .union 545 201), (275, .union 545 202), (199, .union 545 203), (273, .union 545 204),
  (200, .union 545 205), (266, .union 545 206), (289, .union 545 207), (105, .union 545 240), (59, .union 545 242),
  (59, .union 545 244), (460, .union 545 248), (50, .union 545 515), (119, .union 545 517), (3, .union 545 518),
  (119, .union 545 521), (14, .union 545 526), (42, .union 545 527), (8, .union 560 523), (81, .union 568 545),
  (56, .union 641 545), (98, .union 642 545), (9, .union 643 545), (98, .union 644 545), (9, .union 645 545),
  (64, .union 646 545), (98, .union 648 545), (9, .union 649 545), (64, .union 650 545), (64, .union 652 545),
  (8, .union 654 545), (94, .union 704 545), (4, .union 705 522), (30, .union 706 519), (63, .union 706 523),
  (4, .union 708 525), (67, .union 710 545), (24, .union 712 7), (11, .union 712 11), (8, .union 712 519),
  (67, .union 714 545), (67, .union 716 545), (225, .union 1027 545), (21, .union 1027 560), (225, .union 1029 545),
  (21, .union 1029 704), (219, .union 1030 545), (69, .union 1030 712), (30, .union 1031 524), (125, .union 1031 545),
  (93, .union 1033 224), (26, .union 1033 545), (20, .union 1033 704), (107, .union 1033 708), (288, .union 1034 545),
  (39, .union 1035 50), (47, .union 1035 52), (85, .union 1035 53), (12, .union 1035 228), (46, .union 1035 545),
  (288, .union 1036 545), (24, .union 1037 38), (3, .union 1037 42), (22, .union 1037 43), (14, .union 1037 44),
  (39, .union 1037 56), (21, .union 1037 164), (36, .union 1037 226), (56, .union 1037 545), (40, .union 1037 705),
  (308, .union 1038 545), (3, .union 1039 225), (45, .union 1039 228), (176, .union 1039 545), (13, .union 1039 705),
  (6, .union 1057 13), (25, .union 1057 15), (21, .union 1057 226), (25, .union 1057 1035), (5, .union 1058 518),
  (83, .union 1058 522), (7, .union 1059 52), (25, .union 1059 1031), (4, .union 1059 1039), (63, .union 1060 518),
  (31, .union 1061 51), (91, .union 1062 518), (119, .union 1064 526), (31, .union 1065 1031), (5, .union 1065 1061),
  (78, .union 1066 524), (13, .union 1066 526), (37, .union 1068 522), (54, .union 1068 524), (156, .union 1072 545),
  (40, .union 1073 515), (30, .union 1073 525), (10, .union 1073 545), (3, .union 1073 549), (139, .union 1074 545),
  (33, .union 1075 545), (139, .union 1076 545), (33, .union 1077 545), (100, .union 1078 545), (139, .union 1080 545),
  (33, .union 1081 545), (100, .union 1082 545), (100, .union 1084 545), (183, .union 1153 545), (225, .union 1154 545),
  (173, .union 1155 545), (225, .union 1156 545), (173, .union 1157 545), (227, .union 1158 545), (141, .union 1159 545),
  (225, .union 1160 545), (173, .union 1161 545), (227, .union 1162 545), (141, .union 1163 545), (227, .union 1164 545),
  (141, .union 1165 545), (208, .union 1166 545), (45, .union 1184 545), (11, .union 1184 1031), (57, .union 1200 545),
  (262, .union 1216 545), (29, .union 1217 515), (20, .union 1217 523), (131, .union 1217 545), (11, .union 1217 555),
  (275, .union 1218 545), (200, .union 1219 545), (275, .union 1220 545), (200, .union 1221 545), (266, .union 1222 545),
  (275, .union 1224 545), (200, .union 1225 545), (266, .union 1226 545), (266, .union 1228 545), (236, .union 1230 545),
  (16, .union 1248 13), (4, .union 1248 519), (37, .union 1248 522), (58, .union 1264 545), (119, .union 1537 545),
  (76, .union 1538 42), (55, .union 1538 56), (31, .union 1538 1058), (39, .union 1539 50), (51, .union 1539 52),
  (105, .union 1540 44), (56, .union 1540 1060), (19, .union 1541 49), (72, .union 1541 50), (19, .union 1542 46),
  (53, .union 1542 51), (50, .union 1542 52), (22, .union 1542 56), (41, .union 1543 56), (161, .union 1544 545),
  (38, .union 1545 545), (30, .union 1545 1217), (23, .union 1545 1227), (9, .union 1546 545), (135, .union 1546 1227),
  (41, .union 1547 1229), (19, .union 1548 706), (96, .union 1548 1223), (31, .union 1548 1229), (41, .union 1549 1223),
  (21, .union 1550 1223), (86, .union 1550 1229), (97, .union 1664 545), (9, .union 1665 1086), (63, .union 1666 545),
  (63, .union 1668 545), (8, .union 1670 545), (63, .union 1672 545), (8, .union 1674 545), (8, .union 1676 545),
  (6, .union 1728 46), (33, .union 1728 1031), (41, .union 1728 1070), (31, .union 1728 1086), (66, .union 1730 545),
  (66, .union 1732 545), (66, .union 1736 545), (32, .union 1792 525), (166, .union 1792 545), (42, .union 1793 15),
  (30, .union 1793 39), (66, .union 1793 46), (17, .union 1794 45), (175, .union 1794 545), (100, .union 1795 545),
  (193, .union 1796 545), (17, .union 1797 42), (82, .union 1797 545), (166, .union 1798 545), (40, .union 1799 545),
  (193, .union 1800 545), (17, .union 1801 45), (82, .union 1801 545), (166, .union 1802 545), (40, .union 1803 545),
  (166, .union 1804 545), (71, .union 1805 545), (118, .union 1806 545), (111, .union 1920 545), (66, .union 1922 545),
  (66, .union 1924 545), (66, .union 1928 545), (125, .union 1984 545), (69, .union 1986 545), (69, .union 1988 545),
  (69, .union 1992 545), (1100, .known 2047), (762, .known 2046), (888, .known 2045), (888, .known 2043),
  (888, .known 2039), (1000, .known 2031), (1000, .known 1983), (1000, .known 1791), (21601, .fixed 545 true)]

def sevenTree11Node16 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix16 :=
  .leaf sevenTree11Combo16 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix16
    sevenTree11Combo16 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node16

end UnionClosedBoundary.FiniteMask
