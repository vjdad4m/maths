import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo11 : ShapeLPCombo 11 := [
  (6, .score 0), (6, .score 1), (7, .score 2), (6, .score 3), (27, .score 5),
  (27, .score 7), (12, .score 9), (8, .score 10), (78, .union 135 55), (33, .union 142 46),
  (5, .union 142 51), (266, .union 161 15), (78, .union 161 39), (85, .union 161 43), (78, .union 161 45),
  (45, .union 161 46), (137, .union 161 51), (145, .union 161 53), (184, .union 161 54), (137, .union 161 57),
  (142, .union 161 58), (92, .union 161 59), (135, .union 161 60), (85, .union 161 61), (85, .union 161 62),
  (9, .union 161 63), (85, .union 161 139), (78, .union 161 141), (18, .union 161 142), (15, .union 161 143),
  (109, .union 164 161), (20, .union 176 142), (5, .union 195 47), (137, .union 195 161), (135, .union 197 161),
  (135, .union 198 161), (85, .union 199 161), (107, .union 201 161), (142, .union 202 161), (92, .union 203 161),
  (135, .union 204 161), (9, .union 207 161), (10, .union 224 47), (6, .union 224 55), (3, .union 224 142),
  (11, .union 240 205), (5, .union 523 57), (75, .union 523 206), (18, .union 547 525), (34, .union 553 526),
  (34, .union 554 519), (33, .union 560 519), (65, .union 560 526), (26, .union 561 523), (65, .union 561 525),
  (10, .union 562 527), (85, .union 564 527), (10, .union 568 206), (18, .union 568 523), (34, .union 643 525),
  (14, .union 645 519), (14, .union 645 523), (28, .union 646 519), (34, .union 649 526), (34, .union 650 525),
  (28, .union 652 519), (8, .union 704 205), (25, .union 704 523), (65, .union 704 526), (29, .union 704 560),
  (26, .union 705 519), (65, .union 705 527), (28, .union 706 549), (63, .union 706 568), (38, .union 708 519),
  (46, .union 708 562), (23, .union 709 527), (57, .union 712 525), (34, .union 712 562), (15, .union 713 519),
  (16, .union 713 547), (30, .union 714 707), (232, .union 1035 161), (28, .union 1035 556), (254, .union 1037 161),
  (254, .union 1038 161), (229, .union 1039 161), (72, .union 1059 161), (66, .union 1061 161), (66, .union 1062 161),
  (72, .union 1065 161), (49, .union 1066 161), (5, .union 1066 572), (19, .union 1066 1031), (8, .union 1067 525),
  (66, .union 1068 161), (152, .union 1072 161), (4, .union 1072 565), (28, .union 1073 550), (7, .union 1073 566),
  (17, .union 1073 569), (23, .union 1073 570), (23, .union 1073 710), (23, .union 1073 716), (9, .union 1073 1031),
  (129, .union 1074 161), (59, .union 1075 523), (18, .union 1075 526), (72, .union 1155 161), (66, .union 1157 161),
  (66, .union 1158 205), (72, .union 1161 161), (72, .union 1162 161), (218, .union 1537 161), (218, .union 1538 161),
  (205, .union 1539 161), (4, .union 1539 1164), (213, .union 1540 161), (203, .union 1541 161), (203, .union 1542 161),
  (167, .union 1543 161), (62, .union 1544 1164), (12, .union 1544 1216), (52, .union 1544 1218), (70, .union 1544 1222),
  (23, .union 1544 1225), (87, .union 1545 1076), (51, .union 1545 1216), (72, .union 1545 1220), (41, .union 1546 1080),
  (21, .union 1546 1216), (77, .union 1546 1219), (70, .union 1546 1221), (88, .union 1547 1080), (18, .union 1547 1082),
  (70, .union 1547 1084), (70, .union 1548 1077), (8, .union 1548 1163), (122, .union 1548 1217), (4, .union 1548 1225),
  (70, .union 1549 1078), (39, .union 1549 1218), (59, .union 1549 1226), (77, .union 1550 1081), (52, .union 1550 1082),
  (38, .union 1550 1218), (34, .union 1551 201), (72, .union 1568 1216), (22, .union 1569 1224), (22, .union 1570 1224),
  (15, .union 1572 1220), (22, .union 1576 1228), (79, .union 1584 1224), (15, .union 1586 1220), (8, .union 1592 1082),
  (7, .union 1592 1224), (72, .union 1664 1551), (22, .union 1665 161), (3, .union 1666 161), (19, .union 1666 1031),
  (15, .union 1668 161), (22, .union 1672 161), (79, .union 1728 161), (15, .union 1729 161), (15, .union 1730 1228),
  (8, .union 1732 1217), (27, .union 1736 161), (212, .union 1792 161), (51, .union 1792 1225), (132, .union 1793 161),
  (23, .union 1793 563), (3, .union 1793 565), (13, .union 1793 569), (8, .union 1793 570), (7, .union 1793 572),
  (27, .union 1793 1076), (20, .union 1793 1220), (33, .union 1793 1228), (266, .union 1794 161), (233, .union 1795 161),
  (11, .union 1795 572), (260, .union 1796 161), (237, .union 1797 161), (237, .union 1798 161), (189, .union 1799 161),
  (266, .union 1800 161), (226, .union 1801 161), (19, .union 1801 1031), (245, .union 1802 161), (198, .union 1803 161),
  (237, .union 1804 161), (189, .union 1805 161), (189, .union 1806 161), (134, .union 1807 161), (79, .union 1824 1031),
  (15, .union 1825 566), (15, .union 1826 565), (8, .union 1828 563), (8, .union 1832 161), (8, .union 1832 1588),
  (85, .union 1840 161), (79, .union 1920 1031), (15, .union 1921 1585), (15, .union 1922 1031), (8, .union 1924 161),
  (15, .union 1928 1031), (85, .union 1984 161), (9, .union 1985 1226), (9, .union 1986 1226), (9, .union 1992 1076),
  (1100, .known 2047), (867, .known 2046), (867, .known 2045), (852, .known 2043), (867, .known 2039),
  (1000, .known 2031), (1000, .known 1983), (1000, .known 1791), (82, .fixed 545 false), (82, .fixed 546 false),
  (77, .fixed 548 false), (82, .fixed 552 false), (82, .fixed 641 false), (82, .fixed 642 false), (77, .fixed 644 false),
  (82, .fixed 648 false), (112, .fixed 1057 false), (112, .fixed 1058 false), (107, .fixed 1060 false), (112, .fixed 1064 false),
  (112, .fixed 1153 false), (112, .fixed 1154 false), (107, .fixed 1156 false), (112, .fixed 1160 false), (121, .fixed 35 false),
  (116, .fixed 37 false), (116, .fixed 38 false), (121, .fixed 41 false), (121, .fixed 42 false), (116, .fixed 44 false),
  (121, .fixed 131 false), (116, .fixed 133 false), (116, .fixed 134 false), (121, .fixed 137 false), (121, .fixed 138 false),
  (116, .fixed 140 false), (228, .fixed 515 false), (223, .fixed 517 false), (223, .fixed 518 false), (228, .fixed 521 false),
  (228, .fixed 522 false), (223, .fixed 524 false), (258, .fixed 1027 false), (253, .fixed 1029 false), (253, .fixed 1030 false),
  (258, .fixed 1033 false), (258, .fixed 1034 false), (253, .fixed 1036 false), (166, .fixed 49 false), (166, .fixed 50 false),
  (161, .fixed 52 false), (166, .fixed 56 false), (166, .fixed 193 false), (166, .fixed 194 false), (161, .fixed 196 false),
  (166, .fixed 200 false), (262, .fixed 7 false), (267, .fixed 11 false), (262, .fixed 13 false), (262, .fixed 14 false),
  (10180, .fixed 161 true)]

def sevenTree11Node11 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix11 :=
  .leaf sevenTree11Combo11 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix11
    sevenTree11Combo11 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node11

end UnionClosedBoundary.FiniteMask
