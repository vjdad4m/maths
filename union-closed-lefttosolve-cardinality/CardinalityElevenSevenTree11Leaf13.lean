import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo13 : ShapeLPCombo 11 := [
  (101, .score 0), (67, .score 1), (72, .score 2), (72, .score 3), (250, .score 5),
  (209, .score 7), (132, .score 9), (96, .score 10), (313, .union 57 14), (954, .union 135 49),
  (957, .union 139 49), (909, .union 141 49), (1215, .union 142 49), (263, .union 143 49), (76, .union 161 52),
  (2, .union 161 56), (316, .union 162 49), (278, .union 164 49), (281, .union 168 49), (116, .union 176 11),
  (323, .union 176 51), (346, .union 176 53), (263, .union 178 49), (215, .union 180 49), (218, .union 184 49),
  (585, .union 193 39), (321, .union 193 46), (923, .union 193 62), (526, .union 194 46), (783, .union 194 52),
  (254, .union 194 56), (504, .union 194 61), (1156, .union 195 49), (449, .union 195 60), (528, .union 196 43),
  (848, .union 196 56), (608, .union 196 59), (45, .union 196 61), (1225, .union 197 49), (332, .union 197 58),
  (1863, .union 198 49), (633, .union 199 49), (422, .union 199 56), (665, .union 200 53), (1367, .union 200 54),
  (1220, .union 201 49), (42, .union 201 53), (1432, .union 202 49), (307, .union 202 50), (127, .union 202 54),
  (1059, .union 203 49), (1818, .union 204 49), (220, .union 207 56), (785, .union 224 15), (263, .union 226 11),
  (218, .union 232 50), (566, .union 240 14), (300, .union 240 15), (878, .union 519 57), (210, .union 519 242),
  (155, .union 519 248), (152, .union 523 244), (633, .union 525 206), (48, .union 547 523), (3, .union 553 13),
  (309, .union 554 14), (391, .union 560 14), (485, .union 560 205), (631, .union 562 13), (326, .union 562 14),
  (909, .union 564 523), (666, .union 568 13), (246, .union 568 523), (332, .union 643 11), (251, .union 645 14),
  (81, .union 645 525), (398, .union 646 7), (198, .union 646 523), (79, .union 646 526), (335, .union 649 525),
  (37, .union 649 645), (62, .union 650 523), (418, .union 650 527), (630, .union 652 11), (561, .union 704 7),
  (451, .union 704 13), (293, .union 705 14), (556, .union 706 11), (161, .union 707 13), (449, .union 708 560),
  (215, .union 712 228), (184, .union 712 526), (651, .union 712 561), (175, .union 712 709), (717, .union 714 7),
  (298, .union 1031 201), (267, .union 1035 570), (829, .union 1035 708), (165, .union 1035 709), (713, .union 1035 710),
  (693, .union 1037 49), (306, .union 1037 550), (157, .union 1037 566), (112, .union 1037 705), (659, .union 1037 716),
  (437, .union 1038 49), (251, .union 1038 50), (106, .union 1038 566), (325, .union 1038 705), (769, .union 1038 706),
  (343, .union 1038 713), (60, .union 1039 43), (1445, .union 1039 49), (370, .union 1059 13), (322, .union 1061 1031),
  (628, .union 1062 49), (325, .union 1065 11), (624, .union 1066 49), (8, .union 1066 523), (583, .union 1068 7),
  (504, .union 1072 205), (693, .union 1072 527), (208, .union 1072 572), (170, .union 1072 704), (345, .union 1073 206),
  (367, .union 1073 526), (261, .union 1073 556), (1279, .union 1074 526), (341, .union 1075 206), (739, .union 1155 49),
  (691, .union 1157 49), (997, .union 1158 49), (694, .union 1161 49), (1000, .union 1162 15), (374, .union 1537 49),
  (291, .union 1537 705), (159, .union 1537 1217), (871, .union 1537 1218), (1404, .union 1538 49), (419, .union 1538 52),
  (54, .union 1538 206), (56, .union 1538 712), (552, .union 1539 1164), (881, .union 1539 1224), (1224, .union 1540 49),
  (613, .union 1540 50), (59, .union 1540 52), (249, .union 1541 49), (247, .union 1541 51), (698, .union 1541 1080),
  (192, .union 1541 1218), (1691, .union 1542 49), (845, .union 1543 49), (602, .union 1544 1084), (400, .union 1544 1164),
  (111, .union 1544 1184), (626, .union 1544 1216), (160, .union 1544 1224), (34, .union 1545 643), (1071, .union 1545 1076),
  (283, .union 1545 1077), (237, .union 1546 707), (438, .union 1546 1216), (737, .union 1546 1225), (282, .union 1546 1230),
  (287, .union 1547 1081), (562, .union 1547 1220), (286, .union 1548 1080), (564, .union 1548 1216), (796, .union 1548 1217),
  (29, .union 1549 523), (429, .union 1549 704), (235, .union 1549 1216), (97, .union 1549 1222), (564, .union 1550 1082),
  (600, .union 1550 1228), (198, .union 1568 650), (453, .union 1568 1228), (91, .union 1570 1166), (43, .union 1572 14),
  (46, .union 1576 1166), (97, .union 1584 11), (218, .union 1584 1217), (379, .union 1584 1226), (733, .union 1664 1221),
  (204, .union 1664 1222), (154, .union 1665 49), (460, .union 1666 49), (412, .union 1668 49), (415, .union 1672 49),
  (1063, .union 1728 49), (527, .union 1729 49), (451, .union 1730 1078), (58, .union 1732 7), (28, .union 1732 14),
  (12, .union 1732 205), (295, .union 1732 1218), (1181, .union 1736 49), (1165, .union 1792 58), (97, .union 1792 1082),
  (792, .union 1792 1219), (348, .union 1792 1222), (540, .union 1793 45), (1038, .union 1793 1220), (458, .union 1793 1222),
  (1697, .union 1794 49), (91, .union 1794 50), (554, .union 1794 525), (55, .union 1795 15), (1000, .union 1795 60),
  (50, .union 1795 643), (33, .union 1795 1080), (290, .union 1795 1218), (213, .union 1795 1224), (49, .union 1796 15),
  (1777, .union 1796 49), (300, .union 1796 50), (168, .union 1796 1078), (357, .union 1797 51), (19, .union 1797 1080),
  (124, .union 1797 1217), (350, .union 1797 1224), (732, .union 1797 1226), (1956, .union 1798 49), (907, .union 1799 49),
  (1772, .union 1800 49), (310, .union 1800 51), (216, .union 1800 55), (406, .union 1801 52), (136, .union 1801 53),
  (388, .union 1801 55), (656, .union 1801 1031), (1960, .union 1802 49), (912, .union 1803 49), (1901, .union 1804 49),
  (843, .union 1805 49), (1284, .union 1806 49), (1204, .union 1807 49), (694, .union 1824 1031), (533, .union 1840 49),
  (160, .union 1840 1076), (45, .union 1840 1217), (1063, .union 1920 49), (77, .union 1921 49), (451, .union 1922 49),
  (392, .union 1924 49), (396, .union 1928 49), (1188, .union 1984 49), (404, .union 1986 519), (38, .union 1986 1078),
  (199, .union 1992 1080), (178, .union 1992 1166), (11000, .known 2047), (7879, .known 2046), (8592, .known 2045),
  (8481, .known 2043), (8488, .known 2039), (10000, .known 2031), (10000, .known 1983), (10000, .known 1791),
  (618, .fixed 545 false), (855, .fixed 546 false), (818, .fixed 548 false), (821, .fixed 552 false), (904, .fixed 641 false),
  (1142, .fixed 642 false), (1105, .fixed 644 false), (1107, .fixed 648 false), (868, .fixed 1057 false), (1106, .fixed 1058 false),
  (1069, .fixed 1060 false), (1071, .fixed 1064 false), (1155, .fixed 1153 false), (1393, .fixed 1154 false), (1356, .fixed 1156 false),
  (1358, .fixed 1160 false), (1073, .fixed 35 false), (1035, .fixed 37 false), (1273, .fixed 38 false), (1038, .fixed 41 false),
  (1276, .fixed 42 false), (1238, .fixed 44 false), (1359, .fixed 131 false), (1322, .fixed 133 false), (1560, .fixed 134 false),
  (1325, .fixed 137 false), (1563, .fixed 138 false), (1525, .fixed 140 false), (1899, .fixed 515 false), (1862, .fixed 517 false),
  (2100, .fixed 518 false), (1865, .fixed 521 false), (2102, .fixed 522 false), (2065, .fixed 524 false), (2150, .fixed 1027 false),
  (2113, .fixed 1029 false), (2351, .fixed 1030 false), (2115, .fixed 1033 false), (2353, .fixed 1034 false), (2316, .fixed 1036 false),
  (51987, .fixed 49 true)]

def sevenTree11Node13 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix13 :=
  .leaf sevenTree11Combo13 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix13
    sevenTree11Combo13 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node13

end UnionClosedBoundary.FiniteMask
