import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo17 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (18, .score 3), (18, .score 5), (17, .score 7),
  (8, .score 8), (9, .score 9), (9, .score 10), (31, .union 35 15), (45, .union 51 15),
  (1, .union 131 11), (21, .union 131 35), (70, .union 131 41), (70, .union 131 42), (142, .union 131 44),
  (46, .union 131 45), (76, .union 131 46), (142, .union 131 56), (46, .union 131 57), (76, .union 131 58),
  (139, .union 131 60), (82, .union 131 61), (82, .union 131 62), (24, .union 168 131), (9, .union 188 131),
  (1, .union 259 11), (1, .union 259 35), (30, .union 259 45), (30, .union 259 57), (29, .union 259 60),
  (38, .union 259 131), (75, .union 267 131), (54, .union 269 131), (20, .union 269 163), (56, .union 269 177),
  (105, .union 270 51), (45, .union 270 178), (79, .union 271 131), (75, .union 291 131), (83, .union 296 131),
  (92, .union 300 131), (134, .union 305 131), (92, .union 312 131), (101, .union 316 131), (15, .union 393 131),
  (15, .union 394 131), (15, .union 417 131), (15, .union 418 131), (31, .union 515 306), (12, .union 515 396),
  (70, .union 523 131), (140, .union 525 131), (31, .union 526 259), (32, .union 526 307), (26, .union 527 306),
  (48, .union 527 307), (70, .union 547 131), (79, .union 552 131), (88, .union 556 131), (123, .union 561 131),
  (74, .union 563 131), (88, .union 568 131), (96, .union 572 131), (11, .union 649 131), (30, .union 650 131),
  (2, .union 654 434), (11, .union 673 131), (11, .union 674 131), (2, .union 689 131), (2, .union 690 131),
  (86, .union 777 131), (86, .union 778 131), (178, .union 780 131), (94, .union 782 131), (86, .union 801 131),
  (86, .union 802 131), (108, .union 816 131), (94, .union 817 131), (94, .union 818 131), (27, .union 904 131),
  (13, .union 908 131), (27, .union 928 131), (17, .union 1027 172), (17, .union 1027 184), (55, .union 1027 781),
  (21, .union 1027 816), (8, .union 1027 908), (21, .union 1027 944), (73, .union 1035 131), (28, .union 1037 131),
  (15, .union 1037 259), (32, .union 1037 515), (90, .union 1037 897), (65, .union 1038 896), (101, .union 1038 898),
  (72, .union 1039 771), (7, .union 1039 897), (73, .union 1059 131), (82, .union 1064 131), (91, .union 1068 131),
  (61, .union 1073 896), (56, .union 1074 131), (10, .union 1074 515), (69, .union 1074 771), (79, .union 1075 131),
  (91, .union 1080 131), (101, .union 1084 131), (1, .union 1155 515), (39, .union 1155 781), (48, .union 1155 816),
  (14, .union 1161 131), (14, .union 1162 131), (106, .union 1164 131), (6, .union 1165 771), (14, .union 1185 131),
  (14, .union 1186 131), (35, .union 1200 896), (4, .union 1200 897), (6, .union 1201 771), (6, .union 1202 771),
  (103, .union 1283 688), (61, .union 1283 691), (89, .union 1289 131), (89, .union 1290 131), (104, .union 1292 131),
  (78, .union 1292 643), (98, .union 1293 131), (88, .union 1294 131), (11, .union 1294 1027), (89, .union 1313 131),
  (89, .union 1314 131), (67, .union 1328 131), (82, .union 1328 515), (7, .union 1328 643), (26, .union 1328 1027),
  (98, .union 1329 131), (98, .union 1330 131), (39, .union 1408 561), (125, .union 1408 562), (104, .union 1409 1073),
  (31, .union 1410 1074), (6, .union 1410 1166), (67, .union 1410 1200), (30, .union 1416 131), (26, .union 1420 515),
  (30, .union 1440 131), (26, .union 1456 131), (88, .union 1539 396), (7, .union 1539 397), (7, .union 1539 398),
  (51, .union 1539 432), (5, .union 1539 434), (85, .union 1545 131), (85, .union 1546 131), (111, .union 1548 131),
  (66, .union 1548 387), (93, .union 1549 131), (93, .union 1550 131), (85, .union 1569 131), (85, .union 1570 131),
  (177, .union 1584 131), (93, .union 1585 131), (27, .union 1586 131), (40, .union 1586 387), (22, .union 1586 1027),
  (4, .union 1586 1411), (62, .union 1664 306), (99, .union 1664 526), (33, .union 1665 305), (22, .union 1665 525),
  (44, .union 1665 652), (2, .union 1665 653), (38, .union 1666 306), (7, .union 1666 396), (36, .union 1666 562),
  (19, .union 1666 652), (26, .union 1672 131), (21, .union 1676 387), (26, .union 1696 131), (21, .union 1712 259),
  (125, .union 1792 11), (75, .union 1792 35), (9, .union 1792 270), (10, .union 1792 432), (91, .union 1793 141),
  (35, .union 1793 177), (9, .union 1793 269), (40, .union 1793 652), (30, .union 1794 15), (91, .union 1794 142),
  (45, .union 1794 178), (9, .union 1794 306), (15, .union 1795 15), (75, .union 1795 131), (101, .union 1800 131),
  (112, .union 1804 131), (101, .union 1824 131), (112, .union 1840 131), (2, .union 1920 15), (45, .union 1920 131),
  (9, .union 1920 269), (7, .union 1920 270), (46, .union 1920 432), (7, .union 1920 433), (18, .union 1921 269),
  (18, .union 1922 15), (9, .union 1984 15), (122, .union 1984 131), (12, .union 1985 131), (12, .union 1986 131),
  (1100, .known 2047), (785, .known 2046), (785, .known 2045), (1000, .known 2043), (1000, .known 2031),
  (1000, .known 1983), (82, .fixed 137 false), (82, .fixed 138 false), (82, .fixed 161 false), (82, .fixed 162 false),
  (140, .fixed 265 false), (140, .fixed 266 false), (140, .fixed 289 false), (140, .fixed 290 false), (137, .fixed 521 false),
  (137, .fixed 522 false), (137, .fixed 545 false), (137, .fixed 546 false), (140, .fixed 1033 false), (140, .fixed 1034 false),
  (140, .fixed 1057 false), (140, .fixed 1058 false), (152, .fixed 385 false), (152, .fixed 386 false), (148, .fixed 641 false),
  (148, .fixed 642 false), (207, .fixed 769 false), (207, .fixed 770 false), (151, .fixed 1153 false), (151, .fixed 1154 false),
  (210, .fixed 1281 false), (210, .fixed 1282 false), (206, .fixed 1537 false), (206, .fixed 1538 false), (94, .fixed 392 false),
  (94, .fixed 416 false), (91, .fixed 648 false), (91, .fixed 672 false), (149, .fixed 776 false), (149, .fixed 800 false),
  (94, .fixed 1160 false), (94, .fixed 1184 false), (152, .fixed 1288 false), (152, .fixed 1312 false), (149, .fixed 1544 false),
  (149, .fixed 1568 false), (153, .fixed 140 false), (153, .fixed 176 false), (212, .fixed 268 false), (212, .fixed 304 false),
  (208, .fixed 524 false), (208, .fixed 560 false), (211, .fixed 1036 false), (211, .fixed 1072 false), (199, .fixed 13 false),
  (199, .fixed 14 false), (199, .fixed 49 false), (199, .fixed 50 false), (7153, .fixed 131 true)]

def fiveTree40Node17 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix17 :=
  .leaf fiveTree40Combo17 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix17
    fiveTree40Combo17 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node17

end UnionClosedBoundary.FiniteMask
