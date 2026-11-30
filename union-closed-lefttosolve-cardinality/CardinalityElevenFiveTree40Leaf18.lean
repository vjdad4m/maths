import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo18 : ShapeLPCombo 11 := [
  (10, .score 0), (9, .score 1), (28, .score 3), (18, .score 5), (9, .score 7),
  (9, .score 8), (9, .score 9), (9, .score 10), (107, .union 35 13), (73, .union 49 13),
  (135, .union 51 13), (83, .union 131 13), (25, .union 131 44), (84, .union 131 56), (21, .union 141 42),
  (15, .union 141 44), (12, .union 141 46), (19, .union 141 51), (86, .union 142 60), (4, .union 142 62),
  (89, .union 163 13), (21, .union 168 13), (13, .union 172 13), (135, .union 177 13), (180, .union 178 13),
  (98, .union 179 13), (79, .union 259 13), (13, .union 259 41), (2, .union 259 57), (12, .union 259 58),
  (7, .union 259 184), (36, .union 269 35), (37, .union 269 44), (2, .union 269 45), (5, .union 269 177),
  (1, .union 270 50), (7, .union 270 60), (7, .union 271 44), (30, .union 271 49), (31, .union 271 177),
  (89, .union 291 13), (21, .union 296 13), (13, .union 300 13), (135, .union 305 13), (9, .union 305 131),
  (180, .union 306 13), (87, .union 307 13), (13, .union 312 141), (139, .union 387 13), (90, .union 417 13),
  (100, .union 418 13), (181, .union 432 13), (99, .union 433 13), (111, .union 434 13), (5, .union 515 188),
  (10, .union 515 394), (16, .union 525 50), (5, .union 525 184), (18, .union 525 305), (11, .union 525 307),
  (29, .union 525 387), (91, .union 526 396), (89, .union 547 13), (21, .union 552 13), (13, .union 556 13),
  (135, .union 561 13), (3, .union 561 15), (9, .union 561 259), (180, .union 562 13), (98, .union 563 13),
  (13, .union 568 515), (7, .union 643 11), (139, .union 643 13), (9, .union 643 49), (8, .union 643 305),
  (10, .union 650 259), (12, .union 652 49), (79, .union 652 50), (1, .union 654 49), (90, .union 673 13),
  (100, .union 674 13), (181, .union 688 13), (99, .union 689 13), (111, .union 690 13), (2, .union 771 11),
  (139, .union 771 13), (10, .union 778 259), (11, .union 780 13), (90, .union 801 13), (100, .union 802 13),
  (181, .union 816 13), (99, .union 817 13), (111, .union 818 13), (138, .union 896 13), (9, .union 896 14),
  (9, .union 896 49), (178, .union 898 13), (95, .union 899 13), (11, .union 904 259), (100, .union 928 13),
  (112, .union 944 13), (5, .union 1027 572), (57, .union 1027 896), (143, .union 1027 897), (18, .union 1037 561),
  (26, .union 1037 771), (25, .union 1037 897), (19, .union 1038 780), (2, .union 1038 908), (89, .union 1059 13),
  (21, .union 1064 13), (13, .union 1068 13), (135, .union 1073 13), (19, .union 1073 15), (3, .union 1073 131),
  (9, .union 1073 259), (4, .union 1073 643), (180, .union 1074 13), (98, .union 1075 13), (13, .union 1080 515),
  (5, .union 1084 259), (17, .union 1155 11), (139, .union 1155 13), (6, .union 1155 49), (5, .union 1155 561),
  (10, .union 1162 259), (18, .union 1164 49), (29, .union 1164 50), (44, .union 1164 780), (1, .union 1166 49),
  (90, .union 1185 13), (100, .union 1186 13), (181, .union 1200 13), (99, .union 1201 13), (111, .union 1202 13),
  (29, .union 1283 11), (139, .union 1283 13), (10, .union 1290 515), (18, .union 1292 49), (11, .union 1292 1037),
  (90, .union 1313 13), (100, .union 1314 13), (181, .union 1328 13), (99, .union 1329 13), (111, .union 1330 13),
  (132, .union 1408 13), (11, .union 1408 14), (69, .union 1408 1038), (7, .union 1409 13), (29, .union 1409 15),
  (133, .union 1409 515), (178, .union 1410 13), (95, .union 1411 13), (11, .union 1416 515), (2, .union 1420 525),
  (100, .union 1440 13), (112, .union 1456 13), (17, .union 1539 11), (139, .union 1539 13), (9, .union 1539 49),
  (2, .union 1539 259), (10, .union 1546 515), (88, .union 1548 50), (1, .union 1548 398), (1, .union 1548 1294),
  (1, .union 1550 49), (90, .union 1569 13), (100, .union 1570 13), (181, .union 1584 13), (99, .union 1585 13),
  (111, .union 1586 13), (124, .union 1664 14), (9, .union 1664 49), (17, .union 1664 780), (1, .union 1664 782),
  (62, .union 1664 1292), (138, .union 1665 13), (29, .union 1665 15), (1, .union 1665 50), (178, .union 1666 13),
  (95, .union 1667 13), (11, .union 1672 259), (2, .union 1676 259), (100, .union 1696 13), (112, .union 1712 13),
  (130, .union 1792 13), (82, .union 1792 270), (8, .union 1793 13), (9, .union 1793 49), (15, .union 1793 51),
  (65, .union 1793 61), (71, .union 1793 143), (178, .union 1794 13), (98, .union 1795 13), (11, .union 1800 259),
  (1, .union 1804 49), (1, .union 1804 1038), (100, .union 1824 13), (112, .union 1840 13), (178, .union 1920 13),
  (96, .union 1921 13), (108, .union 1922 13), (319, .union 1923 13), (244, .union 1984 13), (104, .union 1985 13),
  (119, .union 1986 13), (1100, .known 2047), (788, .known 2046), (811, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1983), (74, .fixed 137 false), (82, .fixed 138 false), (144, .fixed 161 false),
  (151, .fixed 162 false), (74, .fixed 265 false), (82, .fixed 266 false), (144, .fixed 289 false), (151, .fixed 290 false),
  (74, .fixed 521 false), (82, .fixed 522 false), (144, .fixed 545 false), (151, .fixed 546 false), (74, .fixed 1033 false),
  (82, .fixed 1034 false), (144, .fixed 1057 false), (151, .fixed 1058 false), (204, .fixed 385 false), (212, .fixed 386 false),
  (204, .fixed 641 false), (212, .fixed 642 false), (204, .fixed 769 false), (212, .fixed 770 false), (204, .fixed 1153 false),
  (212, .fixed 1154 false), (204, .fixed 1281 false), (212, .fixed 1282 false), (204, .fixed 1537 false), (212, .fixed 1538 false),
  (82, .fixed 392 false), (152, .fixed 416 false), (82, .fixed 648 false), (152, .fixed 672 false), (82, .fixed 776 false),
  (152, .fixed 800 false), (82, .fixed 1160 false), (152, .fixed 1184 false), (82, .fixed 1288 false), (152, .fixed 1312 false),
  (82, .fixed 1544 false), (152, .fixed 1568 false), (144, .fixed 140 false), (214, .fixed 176 false), (144, .fixed 268 false),
  (214, .fixed 304 false), (144, .fixed 524 false), (214, .fixed 560 false), (144, .fixed 1036 false), (214, .fixed 1072 false),
  (10473, .fixed 13 true)]

def fiveTree40Node18 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix18 :=
  .leaf fiveTree40Combo18 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix18
    fiveTree40Combo18 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node18

end UnionClosedBoundary.FiniteMask
