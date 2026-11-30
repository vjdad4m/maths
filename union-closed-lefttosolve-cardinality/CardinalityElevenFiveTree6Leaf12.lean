import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo12 : ShapeLPCombo 11 := [
  (20, .score 0), (20, .score 1), (5, .score 2), (5, .score 3), (5, .score 4),
  (26, .score 7), (6, .score 8), (7, .score 9), (7, .score 10), (84, .union 131 7),
  (88, .union 131 11), (190, .union 131 13), (37, .union 131 19), (190, .union 131 21), (90, .union 131 25),
  (53, .union 131 27), (292, .union 131 28), (53, .union 131 29), (47, .union 133 131), (43, .union 137 131),
  (68, .union 140 29), (81, .union 140 131), (47, .union 145 131), (47, .union 146 131), (68, .union 148 14),
  (38, .union 148 131), (85, .union 152 131), (11, .union 259 22), (11, .union 259 26), (61, .union 259 131),
  (46, .union 263 131), (46, .union 267 131), (177, .union 269 131), (177, .union 270 131), (46, .union 275 131),
  (177, .union 277 131), (177, .union 278 131), (177, .union 281 131), (177, .union 282 131), (252, .union 284 131),
  (47, .union 284 134), (149, .union 285 131), (93, .union 286 131), (34, .union 385 131), (42, .union 386 131),
  (144, .union 388 131), (144, .union 392 131), (144, .union 400 131), (76, .union 515 131), (38, .union 519 131),
  (38, .union 523 131), (99, .union 525 131), (168, .union 526 131), (38, .union 531 131), (22, .union 533 22),
  (114, .union 533 131), (168, .union 534 131), (168, .union 537 131), (84, .union 538 131), (282, .union 540 131),
  (138, .union 541 131), (37, .union 542 131), (35, .union 641 131), (35, .union 642 131), (137, .union 644 131),
  (137, .union 648 131), (100, .union 652 131), (137, .union 656 131), (85, .union 660 131), (115, .union 664 131),
  (52, .union 668 131), (173, .union 769 131), (82, .union 770 131), (18, .union 770 148), (5, .union 771 7),
  (275, .union 772 131), (30, .union 773 19), (91, .union 773 396), (25, .union 773 770), (275, .union 776 131),
  (56, .union 777 131), (88, .union 778 22), (47, .union 778 138), (293, .union 780 131), (130, .union 781 131),
  (32, .union 782 131), (275, .union 784 131), (5, .union 785 782), (26, .union 786 29), (84, .union 786 412),
  (293, .union 788 131), (32, .union 789 131), (56, .union 789 286), (130, .union 790 131), (293, .union 792 131),
  (130, .union 793 131), (97, .union 794 131), (10, .union 794 404), (290, .union 796 131), (78, .union 797 131),
  (166, .union 798 131), (95, .union 896 774), (1, .union 896 789), (102, .union 900 131), (46, .union 904 131),
  (48, .union 904 770), (15, .union 904 773), (65, .union 908 131), (102, .union 912 131), (7, .union 912 525),
  (65, .union 916 131), (27, .union 920 778), (1, .union 924 131), (76, .union 1027 131), (38, .union 1031 131),
  (38, .union 1035 131), (168, .union 1037 131), (132, .union 1038 131), (36, .union 1038 896), (38, .union 1043 131),
  (22, .union 1045 23), (147, .union 1045 131), (168, .union 1046 131), (168, .union 1049 131), (22, .union 1050 19),
  (84, .union 1050 131), (63, .union 1050 525), (299, .union 1052 131), (118, .union 1053 131), (4, .union 1053 785),
  (71, .union 1054 131), (64, .union 1054 152), (35, .union 1153 131), (35, .union 1154 131), (137, .union 1156 131),
  (209, .union 1160 131), (67, .union 1164 131), (49, .union 1164 538), (137, .union 1168 131), (52, .union 1172 131),
  (115, .union 1176 131), (21, .union 1180 131), (53, .union 1180 782), (173, .union 1281 131), (78, .union 1282 131),
  (24, .union 1283 14), (275, .union 1284 131), (60, .union 1285 14), (102, .union 1285 131), (38, .union 1286 29),
  (124, .union 1286 408), (268, .union 1288 131), (7, .union 1288 1283), (23, .union 1289 14), (88, .union 1289 131),
  (36, .union 1289 538), (21, .union 1290 131), (115, .union 1290 404), (26, .union 1290 771), (293, .union 1292 131),
  (102, .union 1293 131), (17, .union 1293 540), (7, .union 1293 900), (126, .union 1294 131), (5, .union 1294 1293),
  (275, .union 1296 131), (10, .union 1297 22), (56, .union 1297 774), (102, .union 1298 131), (293, .union 1300 131),
  (97, .union 1301 131), (33, .union 1301 396), (130, .union 1302 131), (281, .union 1304 131), (11, .union 1304 774),
  (25, .union 1305 26), (43, .union 1305 131), (44, .union 1305 143), (130, .union 1306 131), (290, .union 1308 131),
  (78, .union 1309 131), (78, .union 1310 131), (16, .union 1408 26), (4, .union 1408 131), (18, .union 1408 1305),
  (95, .union 1412 1282), (14, .union 1412 1289), (59, .union 1416 22), (49, .union 1416 26), (65, .union 1420 25),
  (105, .union 1424 777), (3, .union 1424 1054), (65, .union 1428 1297), (65, .union 1432 131), (1, .union 1436 131),
  (89, .union 1537 26), (62, .union 1537 542), (15, .union 1537 652), (5, .union 1538 30), (139, .union 1538 131),
  (18, .union 1538 920), (7, .union 1539 131), (268, .union 1540 131), (122, .union 1541 131), (8, .union 1541 385),
  (23, .union 1541 794), (153, .union 1542 785), (268, .union 1544 131), (31, .union 1545 23), (39, .union 1545 542),
  (31, .union 1545 660), (52, .union 1545 786), (35, .union 1546 25), (22, .union 1546 131), (32, .union 1546 533),
  (63, .union 1546 1172), (284, .union 1548 131), (119, .union 1549 131), (119, .union 1550 131), (268, .union 1552 131),
  (60, .union 1553 1298), (93, .union 1553 1408), (122, .union 1554 131), (31, .union 1554 1297), (284, .union 1556 131),
  (119, .union 1557 131), (119, .union 1558 131), (284, .union 1560 131), (119, .union 1561 131), (94, .union 1562 131),
  (26, .union 1562 148), (279, .union 1564 131), (65, .union 1565 131), (70, .union 1566 131), (120, .union 1664 131),
  (5, .union 1664 137), (16, .union 1668 14), (79, .union 1668 30), (5, .union 1668 1538), (100, .union 1672 131),
  (12, .union 1676 131), (22, .union 1676 668), (20, .union 1676 920), (100, .union 1680 30), (54, .union 1684 131),
  (42, .union 1687 789), (38, .union 1688 131), (16, .union 1688 1053), (10, .union 1692 131), (263, .union 1792 131),
  (131, .union 1793 156), (15, .union 1793 1539), (137, .union 1794 131), (10, .union 1794 284), (277, .union 1796 131),
  (111, .union 1797 131), (111, .union 1798 131), (277, .union 1800 131), (111, .union 1801 131), (111, .union 1802 131),
  (271, .union 1804 131), (55, .union 1805 131), (55, .union 1806 131), (277, .union 1808 131), (111, .union 1809 131),
  (111, .union 1810 131), (271, .union 1812 131), (55, .union 1813 131), (55, .union 1814 131), (271, .union 1816 131),
  (55, .union 1817 131), (55, .union 1818 131), (244, .union 1820 131), (53, .union 1920 15), (40, .union 1920 782),
  (46, .union 1924 131), (46, .union 1928 131), (46, .union 1936 131), (112, .union 2016 131), (45, .union 2020 131),
  (45, .union 2024 131), (45, .union 2032 131), (1100, .known 2047), (587, .known 2046), (587, .known 2045),
  (892, .known 2043), (892, .known 2039), (892, .known 2031), (22469, .fixed 131 true), (185, .fixed 261 false),
  (185, .fixed 262 false), (185, .fixed 265 false), (185, .fixed 266 false), (185, .fixed 273 false), (185, .fixed 274 false),
  (178, .fixed 517 false), (178, .fixed 518 false), (178, .fixed 521 false), (178, .fixed 522 false), (178, .fixed 529 false),
  (178, .fixed 530 false), (178, .fixed 1029 false), (178, .fixed 1030 false), (178, .fixed 1033 false), (178, .fixed 1034 false),
  (178, .fixed 1041 false), (178, .fixed 1042 false), (287, .fixed 268 false), (287, .fixed 276 false), (287, .fixed 280 false),
  (280, .fixed 524 false), (280, .fixed 532 false), (280, .fixed 536 false), (280, .fixed 1036 false), (280, .fixed 1044 false),
  (280, .fixed 1048 false)]

def fiveTree6Node12 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix12 :=
  .leaf fiveTree6Combo12 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix12
    fiveTree6Combo12 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node12

end UnionClosedBoundary.FiniteMask
