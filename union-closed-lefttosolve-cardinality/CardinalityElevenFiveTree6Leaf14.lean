import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo14 : ShapeLPCombo 11 := [
  (24, .score 0), (23, .score 1), (7, .score 2), (2, .score 3), (3, .score 4),
  (24, .score 7), (12, .score 8), (3, .score 9), (2, .score 10), (47, .union 30 29),
  (26, .union 131 7), (56, .union 131 11), (168, .union 131 13), (53, .union 131 19), (164, .union 131 21),
  (25, .union 131 22), (142, .union 131 25), (95, .union 131 26), (315, .union 131 28), (99, .union 131 30),
  (16, .union 133 131), (26, .union 134 131), (46, .union 137 131), (56, .union 138 131), (9, .union 140 131),
  (43, .union 145 131), (53, .union 146 131), (95, .union 148 131), (174, .union 156 131), (178, .union 261 14),
  (149, .union 261 22), (51, .union 261 25), (108, .union 261 26), (10, .union 261 29), (1857, .union 261 131),
  (159, .union 261 140), (69, .union 261 148), (194, .union 261 152), (211, .union 261 159), (132, .union 265 131),
  (142, .union 266 131), (254, .union 268 131), (95, .union 269 131), (108, .union 270 261), (142, .union 271 131),
  (129, .union 273 131), (211, .union 274 131), (250, .union 276 131), (91, .union 277 131), (104, .union 278 131),
  (280, .union 280 131), (129, .union 281 131), (33, .union 282 131), (109, .union 282 261), (285, .union 284 131),
  (34, .union 285 131), (89, .union 286 131), (42, .union 412 261), (53, .union 515 131), (164, .union 517 131),
  (25, .union 518 131), (149, .union 518 261), (147, .union 521 261), (131, .union 522 131), (73, .union 522 261),
  (31, .union 523 261), (315, .union 524 131), (62, .union 525 131), (73, .union 526 261), (47, .union 526 521),
  (190, .union 529 131), (3, .union 530 154), (197, .union 530 261), (27, .union 531 261), (286, .union 532 131),
  (25, .union 532 261), (170, .union 533 261), (25, .union 534 154), (320, .union 536 131), (208, .union 537 261),
  (221, .union 538 261), (364, .union 540 131), (20, .union 541 131), (150, .union 541 261), (104, .union 542 131),
  (82, .union 542 261), (58, .union 641 131), (53, .union 642 131), (95, .union 644 131), (88, .union 648 131),
  (61, .union 648 261), (18, .union 649 131), (31, .union 650 261), (174, .union 652 261), (53, .union 656 131),
  (137, .union 656 261), (14, .union 657 261), (2, .union 658 154), (97, .union 660 131), (8, .union 664 131),
  (169, .union 668 261), (129, .union 769 131), (139, .union 770 131), (226, .union 772 131), (24, .union 772 404),
  (91, .union 773 131), (90, .union 774 131), (280, .union 776 131), (33, .union 777 131), (40, .union 778 261),
  (285, .union 780 131), (218, .union 781 131), (2, .union 781 660), (50, .union 782 131), (276, .union 784 131),
  (104, .union 785 400), (123, .union 786 131), (281, .union 788 131), (263, .union 789 131), (83, .union 790 131),
  (319, .union 792 131), (114, .union 793 131), (130, .union 794 131), (305, .union 796 131), (396, .union 797 131),
  (57, .union 798 131), (102, .union 896 778), (91, .union 900 131), (129, .union 904 131), (34, .union 908 131),
  (39, .union 908 782), (50, .union 912 131), (91, .union 916 261), (114, .union 920 261), (39, .union 924 261),
  (56, .union 1027 131), (86, .union 1029 131), (25, .union 1030 131), (91, .union 1030 388), (27, .union 1030 896),
  (35, .union 1030 912), (197, .union 1033 131), (12, .union 1034 131), (96, .union 1034 392), (78, .union 1034 525),
  (15, .union 1034 786), (35, .union 1035 1029), (267, .union 1036 131), (51, .union 1036 664), (23, .union 1037 27),
  (19, .union 1037 404), (77, .union 1037 534), (14, .union 1037 774), (40, .union 1037 912), (6, .union 1037 1034),
  (31, .union 1038 660), (194, .union 1041 131), (44, .union 1042 131), (71, .union 1042 396), (6, .union 1042 658),
  (4, .union 1042 664), (47, .union 1042 1029), (32, .union 1042 1038), (31, .union 1043 534), (309, .union 1044 131),
  (6, .union 1044 396), (42, .union 1045 30), (34, .union 1045 404), (67, .union 1045 526), (68, .union 1046 131),
  (31, .union 1046 412), (60, .union 1046 664), (322, .union 1048 131), (1, .union 1048 271), (21, .union 1048 536),
  (2, .union 1049 400), (36, .union 1049 644), (96, .union 1049 777), (100, .union 1050 285), (369, .union 1052 131),
  (111, .union 1053 131), (33, .union 1053 664), (31, .union 1053 1050), (223, .union 1054 391), (46, .union 1153 131),
  (56, .union 1154 131), (168, .union 1156 131), (197, .union 1160 261), (23, .union 1161 131), (36, .union 1162 261),
  (103, .union 1164 131), (18, .union 1164 153), (32, .union 1164 261), (18, .union 1169 29), (18, .union 1170 396),
  (13, .union 1170 660), (34, .union 1172 525), (19, .union 1172 658), (3, .union 1176 785), (16, .union 1176 1049),
  (122, .union 1176 1172), (297, .union 1180 261), (132, .union 1281 131), (69, .union 1282 131), (254, .union 1284 131),
  (67, .union 1285 131), (29, .union 1285 1046), (107, .union 1286 131), (1, .union 1286 1048), (283, .union 1288 131),
  (18, .union 1289 131), (30, .union 1289 534), (73, .union 1289 1282), (51, .union 1290 664), (290, .union 1292 131),
  (79, .union 1293 131), (94, .union 1294 131), (280, .union 1296 131), (1, .union 1297 1035), (129, .union 1297 1038),
  (33, .union 1298 131), (285, .union 1300 131), (73, .union 1301 131), (89, .union 1302 131), (323, .union 1304 131),
  (120, .union 1305 391), (135, .union 1306 131), (311, .union 1308 131), (45, .union 1309 131), (65, .union 1310 261),
  (132, .union 1408 131), (63, .union 1412 131), (33, .union 1412 644), (134, .union 1416 131), (79, .union 1420 131),
  (129, .union 1424 131), (73, .union 1428 131), (96, .union 1432 131), (24, .union 1432 1049), (51, .union 1436 131),
  (34, .union 1537 131), (129, .union 1537 408), (26, .union 1537 660), (204, .union 1538 131), (31, .union 1539 1045),
  (315, .union 1540 131), (100, .union 1541 29), (62, .union 1541 131), (13, .union 1541 1168), (44, .union 1542 648),
  (71, .union 1542 1168), (72, .union 1542 1176), (322, .union 1544 131), (23, .union 1544 400), (20, .union 1545 534),
  (18, .union 1545 785), (26, .union 1545 1164), (66, .union 1545 1168), (12, .union 1546 388), (36, .union 1546 392),
  (40, .union 1546 1049), (43, .union 1546 1168), (95, .union 1546 1290), (369, .union 1548 131), (175, .union 1549 391),
  (50, .union 1550 261), (141, .union 1550 391), (8, .union 1552 27), (328, .union 1552 131), (109, .union 1553 1298),
  (83, .union 1553 1545), (221, .union 1554 261), (364, .union 1556 131), (169, .union 1557 391), (123, .union 1558 131),
  (62, .union 1558 261), (423, .union 1560 131), (299, .union 1561 391), (232, .union 1562 261), (407, .union 1564 131),
  (259, .union 1565 391), (49, .union 1566 131), (129, .union 1566 261), (165, .union 1664 261), (12, .union 1664 1289),
  (16, .union 1664 1553), (13, .union 1665 262), (5, .union 1665 1552), (31, .union 1666 261), (70, .union 1668 261),
  (99, .union 1668 262), (5, .union 1668 1537), (213, .union 1672 261), (111, .union 1676 131), (50, .union 1676 261),
  (14, .union 1676 391), (208, .union 1680 261), (116, .union 1684 261), (54, .union 1684 391), (216, .union 1688 261),
  (145, .union 1692 131), (43, .union 1692 261), (23, .union 1692 391), (280, .union 1792 131), (33, .union 1793 131),
  (96, .union 1793 261), (142, .union 1794 261), (285, .union 1796 131), (169, .union 1797 131), (14, .union 1798 131),
  (75, .union 1798 261), (323, .union 1800 131), (120, .union 1801 131), (231, .union 1802 261), (311, .union 1804 131),
  (45, .union 1805 131), (64, .union 1806 131), (319, .union 1808 131), (19, .union 1809 131), (95, .union 1809 261),
  (111, .union 1810 131), (19, .union 1810 261), (305, .union 1812 131), (134, .union 1813 131), (57, .union 1814 131),
  (352, .union 1816 131), (207, .union 1817 131), (127, .union 1818 131), (319, .union 1820 131), (129, .union 1920 131),
  (106, .union 1924 131), (112, .union 1928 131), (8, .union 1928 261), (45, .union 1932 261), (114, .union 1936 131),
  (39, .union 1940 131), (117, .union 1944 261), (164, .union 2016 131), (81, .union 2020 131), (145, .union 2024 131),
  (44, .union 2028 261), (137, .union 2032 131), (35, .union 2036 261), (13, .union 2040 404), (94, .union 2040 1050),
  (1100, .known 2047), (495, .known 2046), (525, .known 2045), (859, .known 2043), (948, .known 2039),
  (938, .known 2031), (26767, .fixed 131 true), (8904, .fixed 261 true)]

def fiveTree6Node14 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix14 :=
  .leaf fiveTree6Combo14 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix14
    fiveTree6Combo14 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node14

end UnionClosedBoundary.FiniteMask
