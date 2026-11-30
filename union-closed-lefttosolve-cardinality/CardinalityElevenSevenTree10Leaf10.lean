import CardinalityElevenSevenTree10Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree10Combo10 : ShapeLPCombo 11 := [
  (78, .score 0), (78, .score 1), (78, .score 2), (78, .score 3), (78, .score 4),
  (216, .score 6), (167, .score 7), (131, .score 9), (95, .score 10), (106, .union 78 27),
  (440, .union 139 30), (948, .union 139 90), (388, .union 142 83), (189, .union 142 87), (189, .union 142 94),
  (727, .union 143 78), (515, .union 151 30), (212, .union 151 142), (727, .union 155 23), (336, .union 157 71),
  (391, .union 157 142), (612, .union 158 71), (115, .union 158 78), (144, .union 195 27), (241, .union 224 23),
  (310, .union 224 27), (780, .union 226 23), (846, .union 228 29), (65, .union 233 29), (65, .union 236 29),
  (65, .union 241 23), (65, .union 244 23), (323, .union 519 92), (941, .union 523 149), (1388, .union 525 150),
  (948, .union 526 75), (765, .union 526 224), (918, .union 527 135), (141, .union 527 212), (65, .union 527 234),
  (144, .union 531 198), (65, .union 531 227), (65, .union 531 242), (625, .union 533 92), (549, .union 533 147),
  (447, .union 533 149), (65, .union 533 248), (389, .union 534 147), (144, .union 534 197), (144, .union 534 209),
  (144, .union 535 202), (3, .union 535 212), (66, .union 535 226), (65, .union 535 230), (846, .union 535 232),
  (948, .union 537 85), (948, .union 538 77), (765, .union 538 86), (144, .union 540 216), (60, .union 594 225),
  (2191, .union 704 15), (1388, .union 704 156), (2039, .union 704 159), (144, .union 704 210), (520, .union 704 240),
  (469, .union 704 579), (469, .union 704 581), (469, .union 704 582), (469, .union 704 585), (469, .union 704 586),
  (469, .union 704 588), (469, .union 704 593), (325, .union 704 594), (469, .union 704 596), (469, .union 704 600),
  (909, .union 704 643), (909, .union 704 645), (909, .union 704 646), (909, .union 704 649), (909, .union 704 650),
  (909, .union 704 652), (909, .union 704 657), (909, .union 704 658), (142, .union 704 659), (909, .union 704 660),
  (588, .union 704 661), (142, .union 704 662), (909, .union 704 664), (142, .union 704 665), (142, .union 704 666),
  (142, .union 704 668), (142, .union 1031 654), (368, .union 1031 736), (2037, .union 1035 704), (2037, .union 1037 704),
  (2037, .union 1038 704), (204, .union 1039 27), (992, .union 1039 29), (27, .union 1039 533), (2037, .union 1043 704),
  (957, .union 1045 27), (144, .union 1045 201), (386, .union 1045 225), (326, .union 1045 240), (224, .union 1045 543),
  (189, .union 1046 79), (189, .union 1046 91), (189, .union 1046 93), (144, .union 1046 204), (65, .union 1046 229),
  (142, .union 1046 647), (142, .union 1046 651), (142, .union 1046 653), (470, .union 1047 135), (517, .union 1049 30),
  (68, .union 1050 1047), (1709, .union 1052 31), (189, .union 1052 1047), (18, .union 1053 142), (297, .union 1053 1039),
  (1205, .union 1053 1050), (1520, .union 1054 1049), (8350, .union 1055 704), (325, .union 1091 525), (260, .union 1091 531),
  (93, .union 1091 540), (115, .union 1091 542), (765, .union 1093 537), (28, .union 1093 539), (476, .union 1094 153),
  (793, .union 1098 531), (575, .union 1100 523), (793, .union 1105 519), (30, .union 1106 541), (793, .union 1112 1047),
  (697, .union 1155 539), (251, .union 1157 30), (982, .union 1157 1051), (1095, .union 1161 541), (138, .union 1161 1052),
  (470, .union 1162 30), (763, .union 1162 1050), (197, .union 1164 523), (1036, .union 1164 534), (538, .union 1166 1051),
  (224, .union 1169 29), (1009, .union 1169 542), (470, .union 1170 27), (763, .union 1170 1106), (72, .union 1172 531),
  (1161, .union 1172 540), (538, .union 1174 704), (1233, .union 1176 704), (538, .union 1177 704), (1301, .union 1178 704),
  (538, .union 1180 704), (538, .union 1216 1159), (111, .union 1216 1165), (691, .union 1248 704), (1558, .union 1539 704),
  (1558, .union 1541 704), (1558, .union 1542 704), (935, .union 1543 704), (1558, .union 1545 704), (1558, .union 1546 704),
  (935, .union 1547 704), (1558, .union 1548 704), (935, .union 1549 704), (450, .union 1550 147), (401, .union 1550 225),
  (84, .union 1550 594), (137, .union 1553 89), (744, .union 1553 153), (1388, .union 1554 141), (810, .union 1556 89),
  (399, .union 1557 539), (536, .union 1557 1155), (168, .union 1558 153), (767, .union 1558 154), (560, .union 1560 83),
  (183, .union 1560 86), (597, .union 1560 519), (218, .union 1560 1100), (621, .union 1564 154), (314, .union 1601 23),
  (314, .union 1602 540), (314, .union 1604 1564), (314, .union 1608 531), (314, .union 1616 704), (489, .union 1664 704),
  (755, .union 1664 1555), (754, .union 1665 704), (754, .union 1666 704), (754, .union 1668 704), (754, .union 1672 704),
  (754, .union 1680 704), (782, .union 1792 1097), (793, .union 1792 1108), (840, .union 1792 1562), (1943, .union 1793 704),
  (317, .union 1793 1094), (1943, .union 1794 704), (279, .union 1794 1158), (38, .union 1794 1554), (1793, .union 1795 704),
  (681, .union 1796 1158), (677, .union 1796 1553), (902, .union 1796 1600), (1793, .union 1797 704), (1793, .union 1798 704),
  (1014, .union 1799 704), (2260, .union 1800 704), (1793, .union 1801 704), (1793, .union 1802 704), (1014, .union 1803 704),
  (1793, .union 1804 704), (1014, .union 1805 704), (1014, .union 1806 704), (1943, .union 1808 704), (317, .union 1808 1046),
  (1793, .union 1809 704), (1832, .union 1810 704), (1014, .union 1811 704), (1793, .union 1812 704), (1691, .union 1813 704),
  (1331, .union 1814 704), (1793, .union 1816 704), (1014, .union 1817 704), (1854, .union 1818 704), (1014, .union 1820 704),
  (804, .union 1856 704), (212, .union 1856 1173), (273, .union 1857 1158), (273, .union 1858 1031), (1132, .union 1860 704),
  (42, .union 1860 1031), (273, .union 1864 704), (273, .union 1872 1046), (11, .union 1876 704), (538, .union 1920 1163),
  (427, .union 1920 1165), (132, .union 1920 1554), (181, .union 1920 1555), (180, .union 1920 1561), (56, .union 1921 1046),
  (755, .union 1921 1561), (11, .union 1922 1097), (474, .union 1922 1171), (326, .union 1922 1173), (811, .union 1924 704),
  (813, .union 1926 704), (622, .union 1928 704), (189, .union 1928 1046), (63, .union 1936 1171), (748, .union 1936 1556),
  (601, .union 1940 704), (95, .union 1984 1562), (1212, .union 1992 1031), (11000, .known 2047), (8362, .known 2046),
  (8362, .known 2045), (8362, .known 2043), (8362, .known 2039), (8362, .known 2031), (10000, .known 2015),
  (10000, .known 1791), (1394, .fixed 67 false), (1394, .fixed 69 false), (1394, .fixed 70 false), (1394, .fixed 73 false),
  (1394, .fixed 74 false), (1394, .fixed 76 false), (1394, .fixed 81 false), (1394, .fixed 82 false), (1394, .fixed 84 false),
  (1394, .fixed 88 false), (1737, .fixed 131 false), (1737, .fixed 133 false), (1737, .fixed 134 false), (1737, .fixed 137 false),
  (1737, .fixed 138 false), (1737, .fixed 140 false), (1737, .fixed 145 false), (1737, .fixed 146 false), (1737, .fixed 148 false),
  (1737, .fixed 152 false), (1989, .fixed 515 false), (1989, .fixed 517 false), (1989, .fixed 518 false), (1989, .fixed 521 false),
  (1989, .fixed 522 false), (1989, .fixed 524 false), (1989, .fixed 529 false), (1989, .fixed 530 false), (1989, .fixed 532 false),
  (1989, .fixed 536 false), (2241, .fixed 1027 false), (2241, .fixed 1029 false), (2241, .fixed 1030 false), (2241, .fixed 1033 false),
  (2241, .fixed 1034 false), (2241, .fixed 1036 false), (2241, .fixed 1041 false), (2241, .fixed 1042 false), (2241, .fixed 1044 false),
  (2241, .fixed 1048 false), (1022, .fixed 577 false), (1022, .fixed 578 false), (1022, .fixed 580 false), (1022, .fixed 584 false),
  (1022, .fixed 592 false), (1364, .fixed 641 false), (1364, .fixed 642 false), (1364, .fixed 644 false), (1364, .fixed 648 false),
  (1364, .fixed 656 false), (1274, .fixed 1089 false), (1274, .fixed 1090 false), (1274, .fixed 1092 false), (1274, .fixed 1096 false),
  (1274, .fixed 1104 false), (1616, .fixed 1153 false), (1616, .fixed 1154 false), (1616, .fixed 1156 false), (1616, .fixed 1160 false),
  (1616, .fixed 1168 false), (2362, .fixed 7 false), (2362, .fixed 11 false), (2362, .fixed 13 false), (2362, .fixed 14 false),
  (2362, .fixed 19 false), (2362, .fixed 21 false), (2362, .fixed 22 false), (2362, .fixed 25 false), (2362, .fixed 26 false),
  (2362, .fixed 28 false), (769, .fixed 193 false), (769, .fixed 194 false), (769, .fixed 196 false), (769, .fixed 200 false),
  (769, .fixed 208 false), (1869, .fixed 1537 false), (1869, .fixed 1538 false), (1869, .fixed 1540 false), (1869, .fixed 1544 false),
  (1869, .fixed 1552 false), (101990, .fixed 704 true)]

def sevenTree10Node10 : ShapeUnsat 11 sevenTree10Shape sevenTree10Fix10 :=
  .leaf sevenTree10Combo10 (lpPass_from_elevenFast sevenTree10Shape (shapeKnown 11 sevenTree10Shape) sevenTree10Fix10
    sevenTree10Combo10 sevenTree10Slots sevenTree10Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree10Node10

end UnionClosedBoundary.FiniteMask
