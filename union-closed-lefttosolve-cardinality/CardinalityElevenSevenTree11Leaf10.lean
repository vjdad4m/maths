import CardinalityElevenSevenTree11Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree11Combo10 : ShapeLPCombo 11 := [
  (9, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (20, .score 5),
  (20, .score 7), (17, .score 9), (17, .score 10), (62, .union 197 15), (1, .union 198 51),
  (45, .union 201 51), (91, .union 203 15), (5, .union 519 57), (25, .union 519 205), (66, .union 523 205),
  (53, .union 527 205), (44, .union 560 523), (66, .union 562 525), (44, .union 564 519), (44, .union 568 525),
  (73, .union 568 527), (44, .union 704 523), (44, .union 705 519), (13, .union 705 525), (31, .union 708 525),
  (104, .union 1031 201), (48, .union 1035 57), (48, .union 1035 195), (44, .union 1035 197), (21, .union 1035 566),
  (56, .union 1037 51), (41, .union 1037 60), (9, .union 1037 163), (48, .union 1037 197), (4, .union 1038 60),
  (5, .union 1038 560), (36, .union 1038 572), (42, .union 1038 704), (35, .union 1038 706), (69, .union 1038 712),
  (49, .union 1039 57), (74, .union 1039 561), (127, .union 1072 526), (14, .union 1072 1031), (43, .union 1073 15),
  (34, .union 1073 1031), (7, .union 1073 1037), (38, .union 1074 526), (137, .union 1537 39), (137, .union 1537 43),
  (137, .union 1537 45), (167, .union 1537 46), (93, .union 1537 47), (3, .union 1537 51), (164, .union 1537 53),
  (219, .union 1537 54), (31, .union 1537 55), (49, .union 1537 57), (174, .union 1537 58), (5, .union 1537 59),
  (160, .union 1537 60), (156, .union 1537 61), (193, .union 1537 62), (101, .union 1537 63), (137, .union 1537 135),
  (137, .union 1537 139), (137, .union 1537 141), (167, .union 1537 142), (94, .union 1537 143), (9, .union 1537 165),
  (40, .union 1537 166), (9, .union 1537 169), (40, .union 1537 170), (40, .union 1537 172), (122, .union 1537 176),
  (60, .union 1537 177), (91, .union 1537 178), (91, .union 1537 180), (91, .union 1537 184), (16, .union 1537 195),
  (16, .union 1537 197), (33, .union 1537 198), (156, .union 1537 199), (207, .union 1537 202), (42, .union 1537 203),
  (219, .union 1537 204), (194, .union 1537 206), (254, .union 1537 207), (122, .union 1537 224), (60, .union 1537 225),
  (91, .union 1537 226), (91, .union 1537 228), (91, .union 1537 232), (142, .union 1537 240), (63, .union 1537 241),
  (100, .union 1537 242), (100, .union 1537 244), (100, .union 1537 248), (36, .union 1537 547), (36, .union 1537 549),
  (67, .union 1537 550), (36, .union 1537 553), (67, .union 1537 554), (67, .union 1537 556), (94, .union 1537 560),
  (52, .union 1537 562), (33, .union 1537 563), (70, .union 1537 570), (36, .union 1537 643), (36, .union 1537 645),
  (67, .union 1537 646), (36, .union 1537 649), (67, .union 1537 650), (67, .union 1537 652), (3, .union 1537 672),
  (1, .union 1537 705), (33, .union 1537 707), (33, .union 1537 709), (70, .union 1537 710), (48, .union 1537 712),
  (70, .union 1537 716), (33, .union 1537 1059), (33, .union 1537 1061), (64, .union 1537 1062), (33, .union 1537 1065),
  (64, .union 1537 1066), (64, .union 1537 1068), (77, .union 1537 1074), (30, .union 1537 1075), (30, .union 1537 1077),
  (67, .union 1537 1078), (115, .union 1537 1080), (30, .union 1537 1081), (67, .union 1537 1082), (33, .union 1537 1155),
  (33, .union 1537 1157), (64, .union 1537 1158), (33, .union 1537 1161), (64, .union 1537 1162), (64, .union 1537 1164),
  (1, .union 1537 1184), (112, .union 1537 1216), (115, .union 1537 1218), (30, .union 1537 1219), (115, .union 1537 1220),
  (30, .union 1537 1221), (57, .union 1537 1222), (115, .union 1537 1224), (30, .union 1537 1225), (67, .union 1537 1226),
  (27, .union 1537 1228), (115, .union 1538 1076), (6, .union 1538 1216), (34, .union 1539 572), (4, .union 1539 1228),
  (66, .union 1540 198), (56, .union 1540 704), (38, .union 1541 59), (45, .union 1542 58), (12, .union 1542 202),
  (34, .union 1542 566), (79, .union 1544 706), (43, .union 1544 708), (46, .union 1545 519), (5, .union 1545 1166),
  (10, .union 1545 1222), (21, .union 1546 708), (70, .union 1546 714), (24, .union 1548 708), (67, .union 1548 1084),
  (37, .union 1550 1537), (22, .union 1568 1541), (14, .union 1584 526), (22, .union 1664 1539), (14, .union 1728 526),
  (15, .union 1729 566), (4, .union 1729 1070), (46, .union 1792 59), (9, .union 1792 523), (9, .union 1792 525),
  (4, .union 1792 706), (9, .union 1792 1031), (85, .union 1792 1217), (83, .union 1793 51), (28, .union 1793 705),
  (120, .union 1794 198), (23, .union 1794 1216), (33, .union 1795 713), (30, .union 1795 1228), (18, .union 1796 15),
  (67, .union 1796 59), (25, .union 1796 195), (33, .union 1796 569), (63, .union 1797 55), (100, .union 1798 195),
  (23, .union 1800 203), (13, .union 1800 561), (73, .union 1800 564), (33, .union 1800 565), (51, .union 1801 15),
  (12, .union 1801 205), (62, .union 1802 55), (38, .union 1802 57), (24, .union 1804 53), (13, .union 1804 60),
  (18, .union 1804 197), (38, .union 1804 201), (6, .union 1804 1228), (35, .union 1806 1537), (14, .union 1824 1537),
  (6, .union 1840 1537), (14, .union 1920 1537), (7, .union 1984 1537), (1100, .known 2047), (809, .known 2046),
  (880, .known 2045), (880, .known 2043), (880, .known 2039), (1000, .known 2031), (1000, .known 1983),
  (1000, .known 1791), (79, .fixed 545 false), (103, .fixed 546 false), (103, .fixed 548 false), (103, .fixed 552 false),
  (79, .fixed 641 false), (103, .fixed 642 false), (103, .fixed 644 false), (103, .fixed 648 false), (77, .fixed 1057 false),
  (101, .fixed 1058 false), (101, .fixed 1060 false), (101, .fixed 1064 false), (77, .fixed 1153 false), (101, .fixed 1154 false),
  (101, .fixed 1156 false), (101, .fixed 1160 false), (157, .fixed 35 false), (157, .fixed 37 false), (181, .fixed 38 false),
  (157, .fixed 41 false), (181, .fixed 42 false), (181, .fixed 44 false), (157, .fixed 131 false), (157, .fixed 133 false),
  (181, .fixed 134 false), (157, .fixed 137 false), (181, .fixed 138 false), (181, .fixed 140 false), (178, .fixed 515 false),
  (178, .fixed 517 false), (202, .fixed 518 false), (178, .fixed 521 false), (202, .fixed 522 false), (202, .fixed 524 false),
  (176, .fixed 1027 false), (176, .fixed 1029 false), (200, .fixed 1030 false), (176, .fixed 1033 false), (200, .fixed 1034 false),
  (200, .fixed 1036 false), (197, .fixed 49 false), (221, .fixed 50 false), (221, .fixed 52 false), (221, .fixed 56 false),
  (197, .fixed 193 false), (221, .fixed 194 false), (221, .fixed 196 false), (221, .fixed 200 false), (257, .fixed 7 false),
  (257, .fixed 11 false), (257, .fixed 13 false), (280, .fixed 14 false), (58, .fixed 161 false), (82, .fixed 162 false),
  (82, .fixed 164 false), (82, .fixed 168 false), (8124, .fixed 1537 true)]

def sevenTree11Node10 : ShapeUnsat 11 sevenTree11Shape sevenTree11Fix10 :=
  .leaf sevenTree11Combo10 (lpPass_from_elevenFast sevenTree11Shape (shapeKnown 11 sevenTree11Shape) sevenTree11Fix10
    sevenTree11Combo10 sevenTree11Slots sevenTree11Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree11Node10

end UnionClosedBoundary.FiniteMask
