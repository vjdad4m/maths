import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo14 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (8, .score 2), (7, .score 3), (17, .score 5),
  (17, .score 7), (18, .score 9), (10, .score 10), (14, .union 53 11), (101, .union 176 7),
  (45, .union 193 50), (41, .union 194 59), (109, .union 195 60), (14, .union 196 11), (32, .union 196 51),
  (49, .union 197 57), (9, .union 200 52), (19, .union 201 58), (82, .union 203 54), (44, .union 224 11),
  (98, .union 240 11), (65, .union 515 39), (76, .union 515 43), (113, .union 515 45), (113, .union 515 46),
  (45, .union 515 50), (130, .union 515 52), (23, .union 515 53), (11, .union 515 54), (14, .union 515 56),
  (133, .union 515 57), (41, .union 515 60), (127, .union 515 61), (127, .union 515 62), (65, .union 515 135),
  (76, .union 515 139), (79, .union 515 141), (113, .union 515 142), (82, .union 515 161), (82, .union 515 162),
  (110, .union 515 164), (21, .union 515 165), (21, .union 515 166), (119, .union 515 168), (32, .union 515 169),
  (32, .union 515 170), (69, .union 515 172), (63, .union 515 176), (91, .union 515 177), (91, .union 515 178),
  (128, .union 515 180), (139, .union 515 184), (73, .union 515 188), (65, .union 515 193), (95, .union 515 198),
  (68, .union 515 199), (131, .union 515 202), (198, .union 515 204), (47, .union 515 206), (77, .union 515 224),
  (91, .union 515 225), (77, .union 515 226), (128, .union 515 228), (139, .union 515 232), (73, .union 515 236),
  (99, .union 515 240), (100, .union 515 241), (100, .union 515 242), (145, .union 515 244), (8, .union 515 245),
  (8, .union 515 246), (158, .union 515 248), (24, .union 515 249), (24, .union 515 250), (86, .union 515 252),
  (69, .union 517 60), (34, .union 517 141), (33, .union 517 200), (14, .union 519 226), (89, .union 522 52),
  (44, .union 523 224), (9, .union 549 515), (9, .union 550 515), (20, .union 553 515), (20, .union 554 515),
  (23, .union 556 515), (34, .union 556 518), (25, .union 568 13), (5, .union 568 14), (9, .union 645 515),
  (9, .union 646 515), (20, .union 649 515), (20, .union 650 515), (57, .union 652 515), (38, .union 672 515),
  (35, .union 688 515), (21, .union 704 14), (73, .union 708 14), (62, .union 712 13), (2, .union 713 515),
  (14, .union 714 515), (49, .union 716 515), (35, .union 736 515), (32, .union 752 515), (45, .union 1027 56),
  (40, .union 1027 196), (45, .union 1027 200), (31, .union 1027 515), (159, .union 1029 515), (31, .union 1029 564),
  (137, .union 1030 560), (53, .union 1030 712), (67, .union 1031 58), (5, .union 1031 194), (52, .union 1031 202),
  (66, .union 1033 515), (58, .union 1033 572), (43, .union 1033 708), (12, .union 1033 712), (11, .union 1033 713),
  (9, .union 1033 716), (50, .union 1034 197), (65, .union 1034 568), (14, .union 1034 570), (71, .union 1034 704),
  (135, .union 1035 53), (86, .union 1036 193), (63, .union 1036 562), (79, .union 1036 706), (41, .union 1037 59),
  (7, .union 1037 195), (8, .union 1037 197), (18, .union 1037 560), (53, .union 1037 561), (32, .union 1037 568),
  (14, .union 1037 569), (104, .union 1038 51), (48, .union 1038 515), (20, .union 1038 707), (68, .union 1039 201),
  (43, .union 1059 515), (80, .union 1061 515), (80, .union 1062 515), (91, .union 1065 515), (91, .union 1066 515),
  (128, .union 1068 515), (14, .union 1069 515), (85, .union 1072 14), (126, .union 1072 521), (150, .union 1073 515),
  (61, .union 1074 7), (4, .union 1074 515), (85, .union 1074 526), (42, .union 1075 515), (187, .union 1076 515),
  (86, .union 1077 515), (77, .union 1078 515), (9, .union 1078 523), (198, .union 1080 515), (100, .union 1081 515),
  (2, .union 1082 515), (40, .union 1082 519), (58, .union 1082 524), (145, .union 1084 515), (8, .union 1085 515),
  (92, .union 1086 515), (170, .union 1087 515), (43, .union 1155 515), (80, .union 1157 515), (80, .union 1158 515),
  (91, .union 1161 515), (91, .union 1162 515), (128, .union 1164 515), (93, .union 1184 515), (106, .union 1200 515),
  (166, .union 1216 515), (38, .union 1216 518), (6, .union 1216 524), (4, .union 1217 515), (19, .union 1217 521),
  (27, .union 1217 524), (101, .union 1217 525), (64, .union 1218 518), (55, .union 1218 522), (15, .union 1218 524),
  (16, .union 1218 526), (16, .union 1219 7), (25, .union 1219 515), (187, .union 1220 515), (86, .union 1221 515),
  (77, .union 1222 515), (9, .union 1222 523), (131, .union 1224 515), (67, .union 1224 524), (100, .union 1225 515),
  (100, .union 1226 515), (145, .union 1228 515), (101, .union 1229 515), (8, .union 1230 515), (106, .union 1248 515),
  (118, .union 1264 515), (65, .union 1537 196), (27, .union 1537 561), (27, .union 1537 704), (27, .union 1538 50),
  (47, .union 1538 56), (27, .union 1538 194), (13, .union 1538 198), (5, .union 1538 564), (63, .union 1539 205),
  (111, .union 1540 49), (9, .union 1540 197), (27, .union 1540 198), (68, .union 1541 196), (46, .union 1542 58),
  (22, .union 1542 204), (44, .union 1543 56), (57, .union 1543 201), (73, .union 1544 564), (69, .union 1544 705),
  (14, .union 1544 1165), (15, .union 1545 201), (64, .union 1545 205), (79, .union 1546 206), (7, .union 1547 564),
  (14, .union 1547 1166), (1, .union 1548 57), (115, .union 1548 515), (84, .union 1568 515), (30, .union 1569 515),
  (24, .union 1572 515), (35, .union 1576 515), (94, .union 1584 13), (18, .union 1588 14), (32, .union 1592 515),
  (84, .union 1664 515), (30, .union 1665 515), (24, .union 1668 515), (35, .union 1672 515), (94, .union 1728 15),
  (18, .union 1732 11), (26, .union 1736 13), (5, .union 1736 14), (9, .union 1792 13), (9, .union 1792 14),
  (41, .union 1792 194), (9, .union 1792 196), (120, .union 1792 200), (14, .union 1792 1070), (42, .union 1793 58),
  (3, .union 1793 193), (19, .union 1793 195), (36, .union 1793 198), (37, .union 1793 704), (89, .union 1794 49),
  (41, .union 1794 50), (9, .union 1794 58), (17, .union 1795 562), (11, .union 1795 705), (63, .union 1796 15),
  (79, .union 1796 54), (30, .union 1796 200), (3, .union 1796 523), (42, .union 1797 50), (24, .union 1797 201),
  (6, .union 1797 515), (72, .union 1798 515), (68, .union 1800 55), (56, .union 1800 197), (62, .union 1800 515),
  (86, .union 1801 194), (86, .union 1802 56), (131, .union 1804 515), (94, .union 1824 515), (18, .union 1828 515),
  (32, .union 1832 515), (104, .union 1840 515), (28, .union 1848 515), (94, .union 1920 515), (18, .union 1924 515),
  (32, .union 1928 515), (104, .union 1984 515), (21, .union 1988 515), (148, .union 1992 515), (1100, .known 2047),
  (751, .known 2046), (751, .known 2045), (836, .known 2043), (862, .known 2039), (1000, .known 2031),
  (1000, .known 1983), (1000, .known 1791), (73, .fixed 545 false), (73, .fixed 546 false), (101, .fixed 548 false),
  (110, .fixed 552 false), (73, .fixed 641 false), (73, .fixed 642 false), (101, .fixed 644 false), (110, .fixed 648 false),
  (128, .fixed 1057 false), (128, .fixed 1058 false), (156, .fixed 1060 false), (165, .fixed 1064 false), (128, .fixed 1153 false),
  (128, .fixed 1154 false), (156, .fixed 1156 false), (165, .fixed 1160 false), (116, .fixed 35 false), (145, .fixed 37 false),
  (145, .fixed 38 false), (153, .fixed 41 false), (153, .fixed 42 false), (182, .fixed 44 false), (116, .fixed 131 false),
  (145, .fixed 133 false), (145, .fixed 134 false), (153, .fixed 137 false), (153, .fixed 138 false), (182, .fixed 140 false),
  (10345, .fixed 515 true)]

def sevenTree11Node14 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix14 :=
  .leaf sevenTree11Combo14 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix14
    sevenTree11Combo14 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node14

end UnionClosedBoundary.FiniteMask
