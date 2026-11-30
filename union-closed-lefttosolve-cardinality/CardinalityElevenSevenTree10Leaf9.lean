import CardinalityElevenSevenTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree10Combo9 : ShapeLPCombo 11 := [
  (75, .score 0), (75, .score 1), (75, .score 2), (75, .score 3), (75, .score 4),
  (193, .score 6), (193, .score 7), (111, .score 9), (127, .score 10), (389, .union 86 77),
  (727, .union 139 75), (508, .union 139 78), (1235, .union 142 83), (539, .union 143 90), (566, .union 149 77),
  (33, .union 149 85), (139, .union 150 77), (175, .union 151 87), (398, .union 151 94), (561, .union 155 91),
  (573, .union 157 90), (141, .union 158 77), (398, .union 158 87), (34, .union 158 143), (171, .union 195 71),
  (171, .union 197 85), (2299, .union 224 15), (2299, .union 224 23), (2299, .union 224 27), (2299, .union 224 29),
  (2299, .union 224 30), (1874, .union 224 31), (171, .union 226 204), (171, .union 226 212), (171, .union 228 202),
  (171, .union 228 216), (98, .union 229 226), (171, .union 232 198), (171, .union 232 209), (98, .union 232 227),
  (98, .union 232 230), (98, .union 233 226), (98, .union 234 228), (98, .union 236 226), (98, .union 241 228),
  (98, .union 242 232), (98, .union 244 226), (98, .union 248 226), (1973, .union 519 224), (1973, .union 523 224),
  (1973, .union 525 224), (1973, .union 526 224), (1475, .union 527 224), (1973, .union 531 224), (1973, .union 533 224),
  (1973, .union 534 224), (1475, .union 535 224), (1973, .union 537 224), (1973, .union 538 224), (1475, .union 539 224),
  (1973, .union 540 224), (1475, .union 541 224), (508, .union 542 75), (117, .union 542 150), (33, .union 587 542),
  (122, .union 589 90), (52, .union 589 542), (175, .union 595 94), (79, .union 598 93), (808, .union 600 225),
  (175, .union 601 71), (160, .union 604 71), (643, .union 645 594), (595, .union 646 593), (175, .union 651 71),
  (175, .union 653 78), (7, .union 657 586), (71, .union 657 594), (100, .union 658 588), (175, .union 659 71),
  (734, .union 660 579), (12, .union 665 91), (175, .union 668 579), (192, .union 1031 153), (175, .union 1031 661),
  (909, .union 1035 664), (314, .union 1037 593), (790, .union 1037 643), (726, .union 1037 658), (73, .union 1038 147),
  (677, .union 1038 543), (171, .union 1038 581), (909, .union 1038 585), (15, .union 1039 604), (12, .union 1043 155),
  (909, .union 1043 649), (909, .union 1043 652), (846, .union 1045 240), (809, .union 1045 588), (175, .union 1045 660),
  (573, .union 1046 79), (494, .union 1046 93), (96, .union 1046 598), (175, .union 1046 647), (115, .union 1046 654),
  (175, .union 1050 662), (356, .union 1050 736), (1235, .union 1051 135), (175, .union 1052 583), (163, .union 1052 665),
  (175, .union 1052 666), (552, .union 1052 1039), (300, .union 1053 85), (175, .union 1053 597), (60, .union 1053 654),
  (1301, .union 1054 1047), (2323, .union 1055 224), (766, .union 1091 92), (80, .union 1093 86), (42, .union 1093 1039),
  (599, .union 1093 1050), (164, .union 1094 736), (695, .union 1097 154), (766, .union 1098 542), (766, .union 1100 1053),
  (766, .union 1106 1049), (368, .union 1155 1105), (701, .union 1157 1050), (66, .union 1157 1051), (175, .union 1158 602),
  (469, .union 1161 92), (766, .union 1162 1052), (766, .union 1164 86), (167, .union 1169 1039), (142, .union 1170 587),
  (624, .union 1170 1049), (382, .union 1176 596), (377, .union 1248 1046), (738, .union 1539 581), (766, .union 1539 1108),
  (171, .union 1541 201), (101, .union 1541 600), (909, .union 1541 650), (160, .union 1541 1158), (171, .union 1542 210),
  (39, .union 1542 225), (119, .union 1542 643), (45, .union 1542 1093), (766, .union 1542 1112), (297, .union 1542 1161),
  (195, .union 1543 594), (40, .union 1543 1094), (170, .union 1543 1169), (497, .union 1543 1172), (527, .union 1545 596),
  (117, .union 1545 1155), (431, .union 1545 1158), (430, .union 1545 1169), (1120, .union 1546 147), (384, .union 1546 1176),
  (902, .union 1547 586), (909, .union 1548 582), (314, .union 1548 646), (282, .union 1548 1155), (831, .union 1549 657),
  (71, .union 1549 1097), (636, .union 1550 149), (266, .union 1550 645), (1235, .union 1553 141), (1235, .union 1554 89),
  (784, .union 1555 156), (296, .union 1556 153), (731, .union 1557 85), (710, .union 1558 153), (192, .union 1558 154),
  (979, .union 1560 150), (525, .union 1560 1039), (451, .union 1561 156), (37, .union 1562 153), (348, .union 1562 154),
  (42, .union 1601 147), (398, .union 1601 1105), (440, .union 1602 1049), (440, .union 1604 1562), (269, .union 1608 1172),
  (171, .union 1608 1557), (440, .union 1616 1564), (440, .union 1665 224), (440, .union 1666 224), (440, .union 1668 224),
  (440, .union 1672 224), (440, .union 1680 224), (844, .union 1792 1035), (269, .union 1792 1553), (10, .union 1792 1555),
  (1208, .union 1792 1556), (2179, .union 1793 224), (2179, .union 1794 224), (1727, .union 1795 224), (1464, .union 1796 1031),
  (77, .union 1796 1035), (562, .union 1796 1094), (77, .union 1796 1562), (1727, .union 1797 224), (1727, .union 1798 224),
  (2439, .union 1799 224), (2179, .union 1800 224), (1727, .union 1801 224), (1727, .union 1802 224), (1820, .union 1803 224),
  (1727, .union 1804 224), (975, .union 1805 224), (975, .union 1806 224), (2017, .union 1808 224), (162, .union 1808 1541),
  (1997, .union 1809 224), (1727, .union 1810 224), (985, .union 1811 224), (2935, .union 1812 224), (1138, .union 1813 224),
  (975, .union 1814 224), (1727, .union 1816 224), (975, .union 1817 224), (975, .union 1818 224), (975, .union 1820 224),
  (1115, .union 1856 224), (427, .union 1857 1564), (427, .union 1858 1561), (427, .union 1860 224), (319, .union 1864 224),
  (83, .union 1864 658), (25, .union 1864 1561), (158, .union 1872 224), (269, .union 1872 1554), (380, .union 1920 71),
  (553, .union 1920 78), (8, .union 1920 224), (175, .union 1920 590), (319, .union 1921 224), (108, .union 1921 1555),
  (319, .union 1922 224), (108, .union 1922 232), (427, .union 1924 224), (15, .union 1928 226), (309, .union 1928 228),
  (68, .union 1928 1542), (35, .union 1928 1564), (324, .union 1936 224), (103, .union 1936 232), (11000, .known 2047),
  (8425, .known 2046), (8425, .known 2045), (8425, .known 2043), (8425, .known 2039), (8425, .known 2031),
  (10000, .known 2015), (10000, .known 1791), (1597, .fixed 67 false), (1597, .fixed 69 false), (1597, .fixed 70 false),
  (1597, .fixed 73 false), (1597, .fixed 74 false), (1597, .fixed 76 false), (1597, .fixed 81 false), (1597, .fixed 82 false),
  (1597, .fixed 84 false), (1597, .fixed 88 false), (1597, .fixed 131 false), (1597, .fixed 133 false), (1597, .fixed 134 false),
  (1597, .fixed 137 false), (1597, .fixed 138 false), (1597, .fixed 140 false), (1597, .fixed 145 false), (1597, .fixed 146 false),
  (1597, .fixed 148 false), (1597, .fixed 152 false), (2171, .fixed 515 false), (2171, .fixed 517 false), (2171, .fixed 518 false),
  (2171, .fixed 521 false), (2171, .fixed 522 false), (2171, .fixed 524 false), (2171, .fixed 529 false), (2171, .fixed 530 false),
  (2171, .fixed 532 false), (2171, .fixed 536 false), (2060, .fixed 1027 false), (2060, .fixed 1029 false), (2060, .fixed 1030 false),
  (2060, .fixed 1033 false), (2060, .fixed 1034 false), (2060, .fixed 1036 false), (2060, .fixed 1041 false), (2060, .fixed 1042 false),
  (2060, .fixed 1044 false), (2060, .fixed 1048 false), (1343, .fixed 577 false), (1343, .fixed 578 false), (1343, .fixed 580 false),
  (1343, .fixed 584 false), (1343, .fixed 592 false), (1343, .fixed 641 false), (1343, .fixed 642 false), (1343, .fixed 644 false),
  (1343, .fixed 648 false), (1343, .fixed 656 false), (1232, .fixed 1089 false), (1232, .fixed 1090 false), (1232, .fixed 1092 false),
  (1232, .fixed 1096 false), (1232, .fixed 1104 false), (1232, .fixed 1153 false), (1232, .fixed 1154 false), (1232, .fixed 1156 false),
  (1232, .fixed 1160 false), (1232, .fixed 1168 false), (2425, .fixed 7 false), (2425, .fixed 11 false), (2425, .fixed 13 false),
  (2425, .fixed 14 false), (2425, .fixed 19 false), (2425, .fixed 21 false), (2425, .fixed 22 false), (2425, .fixed 25 false),
  (2425, .fixed 26 false), (2425, .fixed 28 false), (769, .fixed 193 false), (769, .fixed 194 false), (769, .fixed 196 false),
  (769, .fixed 200 false), (769, .fixed 208 false), (1806, .fixed 1537 false), (1806, .fixed 1538 false), (1806, .fixed 1540 false),
  (1806, .fixed 1544 false), (1806, .fixed 1552 false), (516, .fixed 704 false), (405, .fixed 1216 false), (979, .fixed 1600 false),
  (979, .fixed 1664 false), (85189, .fixed 224 true)]

def sevenTree10Node9 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix9 :=
  .leaf sevenTree10Combo9 (lpPass_from_elevenFast sevenTree10Shape (shapeKnown 11 sevenTree10Shape) sevenTree10Fix9
    sevenTree10Combo9 sevenTree10Slots sevenTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree10Node9

end UnionClosedBoundary.FiniteMask
