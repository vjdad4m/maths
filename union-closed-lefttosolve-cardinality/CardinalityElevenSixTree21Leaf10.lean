import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo10 : ShapeLPCombo 11 := [
  (131, .score 0), (123, .score 1), (30, .score 2), (188, .score 4), (206, .score 6),
  (103, .score 7), (116, .score 9), (103, .score 10), (831, .union 67 19), (1460, .union 67 21),
  (1762, .union 67 25), (618, .union 88 7), (111, .union 88 69), (16, .union 90 70), (16, .union 91 71),
  (1182, .union 92 67), (139, .union 131 22), (323, .union 133 81), (770, .union 133 84), (81, .union 133 88),
  (273, .union 133 89), (384, .union 134 82), (260, .union 134 84), (78, .union 134 86), (432, .union 134 88),
  (187, .union 134 90), (47, .union 135 21), (1040, .union 145 67), (148, .union 146 7), (609, .union 146 67),
  (344, .union 146 70), (91, .union 147 67), (1747, .union 148 67), (922, .union 149 67), (487, .union 150 67),
  (1959, .union 152 67), (320, .union 153 7), (875, .union 153 69), (165, .union 154 7), (277, .union 154 67),
  (830, .union 154 70), (2104, .union 156 67), (504, .union 157 67), (1111, .union 158 67), (521, .union 196 67),
  (521, .union 208 67), (526, .union 216 67), (214, .union 229 67), (493, .union 230 67), (526, .union 240 67),
  (532, .union 248 67), (471, .union 515 22), (647, .union 515 31), (659, .union 517 67), (107, .union 518 150),
  (952, .union 529 67), (1013, .union 530 67), (1660, .union 532 67), (631, .union 533 67), (887, .union 534 67),
  (1872, .union 536 67), (75, .union 537 67), (65, .union 537 71), (979, .union 538 67), (27, .union 538 70),
  (52, .union 538 135), (1991, .union 540 67), (878, .union 541 67), (973, .union 542 67), (551, .union 577 28),
  (1522, .union 580 26), (18, .union 580 90), (655, .union 581 28), (433, .union 592 67), (141, .union 596 67),
  (45, .union 600 518), (629, .union 641 67), (281, .union 642 28), (84, .union 642 67), (35, .union 642 70),
  (746, .union 643 67), (2210, .union 644 67), (330, .union 645 28), (444, .union 645 69), (1064, .union 646 29),
  (314, .union 646 582), (301, .union 647 26), (167, .union 647 28), (1150, .union 656 67), (154, .union 657 67),
  (232, .union 658 67), (1063, .union 660 67), (1336, .union 664 67), (1188, .union 668 67), (1182, .union 736 67),
  (635, .union 737 67), (1000, .union 740 67), (167, .union 1027 23), (485, .union 1027 28), (511, .union 1027 157),
  (87, .union 1027 537), (251, .union 1027 642), (178, .union 1029 533), (102, .union 1029 538), (368, .union 1029 600),
  (737, .union 1029 642), (514, .union 1029 704), (521, .union 1030 67), (349, .union 1030 582), (516, .union 1030 704),
  (822, .union 1030 708), (406, .union 1031 150), (254, .union 1031 212), (855, .union 1031 537), (639, .union 1041 67),
  (401, .union 1041 518), (1101, .union 1042 67), (91, .union 1043 7), (1747, .union 1044 67), (75, .union 1045 7),
  (409, .union 1045 67), (437, .union 1045 518), (1000, .union 1046 67), (1959, .union 1048 67), (1194, .union 1049 519),
  (804, .union 1050 67), (213, .union 1050 515), (49, .union 1050 518), (207, .union 1050 519), (1905, .union 1052 67),
  (504, .union 1053 67), (195, .union 1053 135), (317, .union 1053 517), (1111, .union 1054 67), (920, .union 1089 641),
  (916, .union 1090 30), (65, .union 1090 642), (444, .union 1092 517), (47, .union 1092 644), (803, .union 1092 645),
  (87, .union 1092 708), (199, .union 1093 1052), (157, .union 1094 642), (278, .union 1094 646), (521, .union 1104 67),
  (254, .union 1108 518), (526, .union 1112 135), (199, .union 1116 67), (1322, .union 1153 67), (282, .union 1153 577),
  (73, .union 1154 19), (579, .union 1154 23), (82, .union 1154 515), (894, .union 1154 578), (71, .union 1154 582),
  (555, .union 1155 29), (175, .union 1155 30), (129, .union 1155 90), (141, .union 1156 31), (2047, .union 1156 67),
  (136, .union 1156 1093), (20, .union 1156 1094), (840, .union 1157 22), (231, .union 1157 29), (619, .union 1157 91),
  (827, .union 1158 518), (191, .union 1158 1094), (606, .union 1159 30), (1238, .union 1168 67), (267, .union 1169 67),
  (345, .union 1170 67), (1176, .union 1172 67), (1448, .union 1176 67), (215, .union 1177 67), (310, .union 1178 67),
  (1326, .union 1180 67), (189, .union 1216 517), (451, .union 1220 517), (171, .union 1220 1029), (1294, .union 1248 67),
  (27, .union 1249 67), (122, .union 1250 67), (1138, .union 1252 67), (43, .union 1537 21), (12, .union 1537 31),
  (1452, .union 1537 67), (43, .union 1537 193), (161, .union 1538 22), (1019, .union 1538 27), (232, .union 1538 30),
  (8, .union 1538 67), (191, .union 1538 1218), (746, .union 1539 226), (2210, .union 1540 67), (47, .union 1540 229),
  (853, .union 1541 224), (294, .union 1541 228), (430, .union 1541 230), (1655, .union 1542 228), (381, .union 1543 225),
  (87, .union 1543 229), (1150, .union 1552 67), (154, .union 1553 67), (232, .union 1554 67), (1063, .union 1556 67),
  (1336, .union 1560 67), (77, .union 1561 1029), (172, .union 1562 67), (1188, .union 1564 67), (550, .union 1600 224),
  (480, .union 1600 229), (78, .union 1602 226), (249, .union 1604 224), (660, .union 1604 225), (1747, .union 1664 67),
  (141, .union 1665 7), (409, .union 1665 67), (187, .union 1665 224), (184, .union 1665 226), (1000, .union 1666 67),
  (1831, .union 1668 67), (483, .union 1669 67), (199, .union 1669 220), (1605, .union 1670 67), (254, .union 1728 7),
  (749, .union 1760 67), (1015, .union 1792 67), (377, .union 1792 194), (714, .union 1792 198), (113, .union 1792 1217),
  (249, .union 1792 1220), (877, .union 1793 193), (434, .union 1793 1093), (539, .union 1793 1216), (485, .union 1794 131),
  (19, .union 1794 134), (604, .union 1794 194), (78, .union 1794 706), (201, .union 1794 1094), (390, .union 1794 1216),
  (151, .union 1794 1220), (801, .union 1795 67), (2627, .union 1796 67), (132, .union 1796 198), (866, .union 1797 196),
  (768, .union 1797 197), (182, .union 1797 1092), (238, .union 1798 70), (629, .union 1798 131), (631, .union 1798 134),
  (240, .union 1798 196), (110, .union 1798 226), (64, .union 1798 1092), (462, .union 1799 135), (1336, .union 1808 67),
  (77, .union 1809 67), (172, .union 1810 67), (1188, .union 1812 67), (1521, .union 1816 67), (1313, .union 1820 67),
  (698, .union 1856 133), (217, .union 1856 134), (232, .union 1856 135), (34, .union 1856 1153), (249, .union 1860 131),
  (1, .union 1860 133), (750, .union 1860 1158), (1592, .union 1920 67), (511, .union 1920 71), (1016, .union 1921 67),
  (1111, .union 1922 67), (2127, .union 1924 67), (1478, .union 1926 67), (199, .union 1984 7), (144, .union 2016 67),
  (11000, .known 2047), (7243, .known 2046), (7425, .known 2045), (9364, .known 2043), (10000, .known 2039),
  (10000, .known 2015), (10000, .known 1791), (102392, .fixed 67 true)]

def sixTree21Node10 : ShapeUnsat 11 sixTree21Shape sixTree21Fix10 :=
  .leaf sixTree21Combo10 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix10
    sixTree21Combo10 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node10

end UnionClosedBoundary.FiniteMask
