import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo8 : ShapeLPCombo 11 := [
  (77, .score 0), (77, .score 1), (77, .score 2), (77, .score 3), (212, .score 5),
  (189, .score 7), (145, .score 9), (145, .score 10), (347, .union 135 43), (443, .union 141 46),
  (769, .union 141 51), (719, .union 142 39), (493, .union 142 51), (111, .union 176 51), (111, .union 176 53),
  (111, .union 176 54), (111, .union 176 60), (697, .union 177 15), (697, .union 178 53), (697, .union 180 15),
  (1000, .union 195 45), (172, .union 195 58), (23, .union 197 53), (1235, .union 197 54), (652, .union 197 60),
  (887, .union 198 58), (222, .union 198 176), (260, .union 199 53), (455, .union 199 60), (655, .union 199 184),
  (351, .union 202 54), (257, .union 202 60), (896, .union 203 62), (323, .union 204 51), (843, .union 204 61),
  (301, .union 224 43), (234, .union 224 47), (222, .union 224 60), (111, .union 224 195), (111, .union 224 198),
  (697, .union 225 206), (522, .union 232 207), (242, .union 240 203), (434, .union 519 57), (370, .union 519 201),
  (446, .union 523 228), (741, .union 523 248), (660, .union 525 57), (330, .union 527 205), (394, .union 549 205),
  (141, .union 553 519), (394, .union 554 527), (660, .union 562 519), (348, .union 564 523), (466, .union 564 526),
  (276, .union 564 527), (253, .union 645 553), (347, .union 646 242), (259, .union 646 568), (606, .union 649 526),
  (347, .union 652 57), (832, .union 705 568), (946, .union 706 525), (354, .union 706 526), (77, .union 707 201),
  (94, .union 707 228), (354, .union 707 645), (741, .union 708 241), (448, .union 708 244), (212, .union 712 57),
  (1091, .union 712 561), (354, .union 713 709), (276, .union 714 713), (742, .union 1035 204), (79, .union 1035 232),
  (781, .union 1035 240), (3, .union 1035 706), (626, .union 1037 195), (278, .union 1037 202), (96, .union 1037 232),
  (606, .union 1037 650), (25, .union 1038 47), (1111, .union 1038 59), (470, .union 1038 143), (370, .union 1039 240),
  (394, .union 1039 550), (394, .union 1059 139), (394, .union 1061 58), (394, .union 1062 1031), (394, .union 1065 202),
  (394, .union 1066 15), (394, .union 1068 562), (386, .union 1073 15), (8, .union 1073 39), (697, .union 1073 226),
  (273, .union 1074 39), (818, .union 1074 139), (370, .union 1075 201), (921, .union 1076 201), (236, .union 1155 1039),
  (370, .union 1155 1082), (557, .union 1157 46), (49, .union 1157 143), (606, .union 1158 53), (606, .union 1161 55),
  (313, .union 1162 176), (293, .union 1162 244), (244, .union 1539 58), (126, .union 1539 1080), (630, .union 1539 1222),
  (268, .union 1541 61), (91, .union 1541 688), (370, .union 1541 1084), (182, .union 1541 1184), (89, .union 1541 1219),
  (630, .union 1542 202), (370, .union 1542 563), (259, .union 1543 710), (646, .union 1545 205), (354, .union 1545 714),
  (170, .union 1546 201), (673, .union 1546 206), (157, .union 1546 228), (259, .union 1547 652), (394, .union 1548 242),
  (606, .union 1548 643), (259, .union 1549 705), (44, .union 1550 57), (104, .union 1550 707), (111, .union 1550 1217),
  (278, .union 1568 1078), (210, .union 1568 1081), (180, .union 1584 526), (212, .union 1584 705), (93, .union 1584 1078),
  (542, .union 1664 1164), (394, .union 1728 556), (264, .union 1728 710), (39, .union 1728 1080), (215, .union 1792 63),
  (370, .union 1792 566), (370, .union 1792 569), (370, .union 1792 570), (370, .union 1792 572), (106, .union 1792 710),
  (170, .union 1792 1076), (865, .union 1793 135), (630, .union 1793 1228), (91, .union 1793 1248), (111, .union 1793 1664),
  (182, .union 1794 672), (91, .union 1794 1200), (854, .union 1794 1224), (571, .union 1794 1225), (64, .union 1795 1164),
  (1047, .union 1795 1220), (370, .union 1796 1077), (586, .union 1796 1218), (291, .union 1796 1221), (449, .union 1796 1224),
  (42, .union 1797 184), (276, .union 1797 709), (163, .union 1797 1221), (630, .union 1797 1226), (39, .union 1798 15),
  (689, .union 1798 198), (232, .union 1798 203), (37, .union 1798 562), (114, .union 1798 708), (215, .union 1799 224),
  (505, .union 1800 55), (1192, .union 1800 1217), (695, .union 1801 1080), (160, .union 1801 1081), (256, .union 1801 1220),
  (880, .union 1802 1031), (231, .union 1802 1080), (215, .union 1803 176), (394, .union 1804 547), (717, .union 1804 1218),
  (215, .union 1805 62), (71, .union 1806 523), (145, .union 1806 716), (485, .union 1824 716), (91, .union 1840 736),
  (332, .union 1840 1031), (59, .union 1840 1225), (540, .union 1920 1219), (157, .union 1920 1221), (352, .union 1984 43),
  (370, .union 1984 565), (19, .union 1984 1221), (11000, .known 2047), (8374, .known 2046), (8374, .known 2045),
  (8374, .known 2043), (8374, .known 2039), (10000, .known 2031), (10000, .known 1983), (10000, .known 1791),
  (960, .fixed 545 false), (960, .fixed 546 false), (960, .fixed 548 false), (960, .fixed 552 false), (1125, .fixed 641 false),
  (1125, .fixed 642 false), (1125, .fixed 644 false), (1125, .fixed 648 false), (960, .fixed 1057 false), (960, .fixed 1058 false),
  (960, .fixed 1060 false), (960, .fixed 1064 false), (1125, .fixed 1153 false), (1125, .fixed 1154 false), (1125, .fixed 1156 false),
  (1125, .fixed 1160 false), (1431, .fixed 35 false), (1431, .fixed 37 false), (1431, .fixed 38 false), (1431, .fixed 41 false),
  (1431, .fixed 42 false), (1431, .fixed 44 false), (1596, .fixed 131 false), (1596, .fixed 133 false), (1596, .fixed 134 false),
  (1596, .fixed 137 false), (1596, .fixed 138 false), (1596, .fixed 140 false), (1902, .fixed 515 false), (1902, .fixed 517 false),
  (1902, .fixed 518 false), (1902, .fixed 521 false), (1902, .fixed 522 false), (1902, .fixed 524 false), (1902, .fixed 1027 false),
  (1902, .fixed 1029 false), (1902, .fixed 1030 false), (1902, .fixed 1033 false), (1902, .fixed 1034 false), (1902, .fixed 1036 false),
  (1973, .fixed 49 false), (1973, .fixed 50 false), (1973, .fixed 52 false), (1973, .fixed 56 false), (2138, .fixed 193 false),
  (2138, .fixed 194 false), (2138, .fixed 196 false), (2138, .fixed 200 false), (2374, .fixed 7 false), (2374, .fixed 11 false),
  (2374, .fixed 13 false), (2374, .fixed 14 false), (653, .fixed 161 false), (653, .fixed 162 false), (653, .fixed 164 false),
  (653, .fixed 168 false), (1431, .fixed 1537 false), (1431, .fixed 1538 false), (1431, .fixed 1540 false), (1431, .fixed 1544 false),
  (1502, .fixed 560 false), (1667, .fixed 704 false), (1502, .fixed 1072 false), (1667, .fixed 1216 false)]

def sevenTree11Node8 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix8 :=
  .leaf sevenTree11Combo8 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix8
    sevenTree11Combo8 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node8

end UnionClosedBoundary.FiniteMask
