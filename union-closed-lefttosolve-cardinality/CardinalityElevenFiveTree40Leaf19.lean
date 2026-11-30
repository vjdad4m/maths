import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo19 : ShapeLPCombo 11 := [
  (5, .score 0), (5, .score 1), (36, .score 3), (12, .score 5), (28, .score 7),
  (5, .score 8), (5, .score 9), (5, .score 10), (28, .union 56 15), (22, .union 61 14),
  (67, .union 131 11), (4, .union 131 56), (247, .union 140 35), (32, .union 140 41), (32, .union 140 42),
  (68, .union 140 44), (27, .union 140 45), (26, .union 140 46), (283, .union 140 49), (283, .union 140 50),
  (303, .union 140 51), (36, .union 140 56), (27, .union 140 57), (26, .union 140 58), (73, .union 140 60),
  (21, .union 140 62), (50, .union 163 140), (122, .union 176 140), (59, .union 177 14), (38, .union 177 140),
  (75, .union 178 13), (20, .union 178 140), (50, .union 179 140), (279, .union 259 140), (16, .union 267 131),
  (28, .union 267 140), (117, .union 268 140), (91, .union 269 140), (90, .union 270 140), (18, .union 271 140),
  (263, .union 291 140), (37, .union 296 140), (254, .union 304 140), (309, .union 305 140), (308, .union 306 140),
  (310, .union 307 140), (33, .union 312 140), (56, .union 417 140), (55, .union 418 140), (55, .union 432 140),
  (57, .union 433 140), (56, .union 434 140), (271, .union 515 140), (44, .union 523 131), (17, .union 524 259),
  (34, .union 524 304), (46, .union 524 387), (20, .union 524 432), (1, .union 526 396), (27, .union 526 432),
  (43, .union 527 140), (263, .union 547 140), (37, .union 552 140), (33, .union 556 140), (280, .union 560 140),
  (8, .union 560 526), (309, .union 561 140), (308, .union 562 140), (310, .union 563 140), (33, .union 568 140),
  (29, .union 572 140), (11, .union 643 140), (56, .union 673 140), (55, .union 674 140), (15, .union 688 14),
  (87, .union 688 525), (57, .union 689 140), (56, .union 690 140), (326, .union 771 140), (50, .union 777 140),
  (49, .union 778 140), (50, .union 781 140), (49, .union 782 140), (269, .union 801 140), (268, .union 802 140),
  (315, .union 816 140), (318, .union 817 140), (316, .union 818 140), (298, .union 819 140), (140, .union 896 140),
  (119, .union 897 140), (118, .union 898 140), (78, .union 899 140), (61, .union 928 140), (64, .union 944 140),
  (292, .union 1027 140), (36, .union 1035 643), (25, .union 1036 271), (25, .union 1036 515), (64, .union 1036 643),
  (67, .union 1037 387), (16, .union 1037 780), (3, .union 1038 643), (36, .union 1039 780), (257, .union 1059 140),
  (32, .union 1064 140), (27, .union 1068 140), (283, .union 1072 140), (304, .union 1073 140), (303, .union 1074 140),
  (303, .union 1075 140), (27, .union 1080 1038), (10, .union 1155 11), (40, .union 1155 140), (44, .union 1155 780),
  (3, .union 1155 1035), (51, .union 1185 140), (50, .union 1186 140), (65, .union 1200 140), (31, .union 1200 1038),
  (51, .union 1201 140), (50, .union 1202 140), (321, .union 1283 140), (45, .union 1289 140), (44, .union 1290 140),
  (91, .union 1292 140), (44, .union 1293 140), (43, .union 1294 140), (264, .union 1313 140), (263, .union 1314 140),
  (309, .union 1328 140), (311, .union 1329 140), (310, .union 1330 140), (291, .union 1331 140), (136, .union 1408 140),
  (114, .union 1409 140), (113, .union 1410 140), (71, .union 1411 140), (17, .union 1420 14), (56, .union 1440 140),
  (57, .union 1456 140), (321, .union 1539 140), (45, .union 1545 140), (44, .union 1546 140), (91, .union 1548 140),
  (44, .union 1549 140), (43, .union 1550 140), (264, .union 1569 140), (263, .union 1570 140), (254, .union 1571 140),
  (309, .union 1584 140), (311, .union 1585 140), (310, .union 1586 140), (291, .union 1587 140), (3, .union 1664 13),
  (119, .union 1664 140), (14, .union 1664 1038), (114, .union 1665 140), (113, .union 1666 140), (71, .union 1667 140),
  (56, .union 1696 140), (57, .union 1712 140), (301, .union 1792 140), (327, .union 1793 140), (326, .union 1794 140),
  (331, .union 1795 140), (21, .union 1800 15), (2, .union 1800 300), (17, .union 1800 526), (10, .union 1800 1155),
  (36, .union 1804 15), (14, .union 1804 140), (269, .union 1824 140), (261, .union 1825 140), (260, .union 1826 140),
  (318, .union 1840 140), (300, .union 1841 140), (298, .union 1842 140), (22, .union 1843 1084), (35, .union 1920 13),
  (31, .union 1920 300), (4, .union 1920 525), (37, .union 1920 526), (3, .union 1920 1037), (9, .union 1920 1038),
  (79, .union 1921 140), (78, .union 1922 140), (228, .union 1923 140), (135, .union 1984 140), (84, .union 1985 140),
  (83, .union 1986 140), (1100, .known 2047), (893, .known 2046), (891, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1983), (86, .fixed 161 false), (85, .fixed 162 false), (82, .fixed 265 false),
  (81, .fixed 266 false), (252, .fixed 289 false), (251, .fixed 290 false), (82, .fixed 521 false), (81, .fixed 522 false),
  (252, .fixed 545 false), (251, .fixed 546 false), (78, .fixed 1033 false), (77, .fixed 1034 false), (248, .fixed 1057 false),
  (247, .fixed 1058 false), (136, .fixed 385 false), (135, .fixed 386 false), (136, .fixed 641 false), (135, .fixed 642 false),
  (301, .fixed 769 false), (300, .fixed 770 false), (132, .fixed 1153 false), (131, .fixed 1154 false), (297, .fixed 1281 false),
  (296, .fixed 1282 false), (297, .fixed 1537 false), (296, .fixed 1538 false), (90, .fixed 416 false), (90, .fixed 672 false),
  (86, .fixed 776 false), (256, .fixed 800 false), (86, .fixed 1184 false), (82, .fixed 1288 false), (252, .fixed 1312 false),
  (82, .fixed 1544 false), (252, .fixed 1568 false), (21072, .fixed 140 true)]

def fiveTree40Node19 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix19 :=
  .leaf fiveTree40Combo19 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix19
    fiveTree40Combo19 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node19

end UnionClosedBoundary.FiniteMask
