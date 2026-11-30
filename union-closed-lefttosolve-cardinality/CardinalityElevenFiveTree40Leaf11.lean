import CardinalityElevenFiveTree40Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree40Combo11 : ShapeLPCombo 11 := [
  (55253, .score 0), (67980, .score 1), (224242, .score 3), (224242, .score 5), (107071, .score 7),
  (107071, .score 8), (107071, .score 9), (107071, .score 10), (351818, .union 57 46), (114545, .union 57 51),
  (80505, .union 60 51), (466364, .union 139 45), (191111, .union 141 51), (318889, .union 142 62), (742172, .union 163 15),
  (940505, .union 177 141), (406364, .union 178 142), (1000000, .union 178 143), (554485, .union 267 51), (351818, .union 269 58),
  (580404, .union 269 177), (676010, .union 270 60), (458889, .union 270 61), (301010, .union 271 142), (589253, .union 271 179),
  (557273, .union 393 306), (557273, .union 417 397), (442727, .union 418 396), (301010, .union 433 387), (12727, .union 433 397),
  (369131, .union 523 307), (364747, .union 525 387), (53939, .union 547 434), (855152, .union 547 525), (376061, .union 562 434),
  (1000000, .union 563 526), (1054545, .union 643 432), (301010, .union 643 525), (557273, .union 649 307), (119515, .union 650 387),
  (430000, .union 652 398), (101616, .union 654 561), (123232, .union 673 306), (73596, .union 673 307), (300061, .union 674 526),
  (211717, .union 688 306), (272889, .union 688 652), (245253, .union 689 433), (386869, .union 690 306), (301010, .union 782 781),
  (557273, .union 801 780), (301010, .union 816 771), (557273, .union 899 777), (90909, .union 1035 904), (1331879, .union 1038 771),
  (453475, .union 1039 897), (45333, .union 1059 817), (240707, .union 1074 802), (363030, .union 1074 898), (141596, .union 1075 818),
  (858404, .union 1075 898), (1030303, .union 1155 562), (497273, .union 1155 780), (275838, .union 1161 898), (351818, .union 1162 899),
  (178081, .union 1164 643), (202020, .union 1165 899), (301010, .union 1165 1155), (442727, .union 1186 897), (11232, .union 1200 1035),
  (1043313, .union 1200 1037), (430000, .union 1202 643), (142667, .union 1283 674), (569939, .union 1283 688), (72424, .union 1283 816),
  (177778, .union 1283 1035), (226525, .union 1283 1037), (74485, .union 1283 1038), (301010, .union 1283 1073), (398808, .union 1283 1164),
  (330747, .union 1290 771), (111980, .union 1290 1155), (624545, .union 1292 897), (430000, .union 1292 1166), (356121, .union 1313 387),
  (201152, .union 1313 781), (351818, .union 1314 1039), (576889, .union 1328 561), (477657, .union 1328 1164), (809192, .union 1409 1073),
  (802626, .union 1409 1074), (90909, .union 1410 928), (779535, .union 1410 1059), (557273, .union 1410 1185), (288404, .union 1411 818),
  (242303, .union 1411 1035), (410707, .union 1411 1073), (90909, .union 1416 1314), (90909, .union 1440 1161), (177778, .union 1539 523),
  (301010, .union 1539 561), (442727, .union 1539 778), (190525, .union 1539 1161), (570000, .union 1539 1201), (281596, .union 1539 1329),
  (106303, .union 1545 526), (105071, .union 1545 817), (194707, .union 1545 1039), (84222, .union 1545 1059), (66970, .union 1545 1165),
  (351657, .union 1546 652), (91071, .union 1546 897), (442727, .union 1548 394), (288606, .union 1548 396), (323212, .union 1548 650),
  (541394, .union 1549 561), (28606, .union 1549 654), (360444, .union 1550 673), (69556, .union 1550 1410), (127273, .union 1569 306),
  (430000, .union 1569 1330), (251071, .union 1570 1037), (232303, .union 1584 305), (822242, .union 1584 387), (11010, .union 1585 433),
  (558990, .union 1585 1293), (43131, .union 1586 690), (386869, .union 1586 1035), (1288606, .union 1665 305), (323212, .union 1665 396),
  (1000000, .union 1666 527), (299778, .union 1666 654), (197495, .union 1666 1329), (909091, .union 1667 291), (202020, .union 1667 802),
  (67838, .union 1672 781), (23071, .union 1672 1155), (90909, .union 1696 1329), (932081, .union 1793 51), (109737, .union 1793 271),
  (570000, .union 1793 653), (207121, .union 1794 60), (588687, .union 1794 269), (271465, .union 1794 270), (430000, .union 1794 1294),
  (362182, .union 1795 523), (557273, .union 1795 1289), (191657, .union 1795 1570), (90909, .union 1800 1162), (90909, .union 1824 15),
  (380101, .union 1920 142), (410747, .union 1920 179), (354606, .union 1920 267), (681111, .union 1921 816), (360404, .union 1922 15),
  (11010, .union 1922 1293), (169697, .union 1922 1411), (679242, .union 1984 15), (442727, .union 1984 139), (166919, .union 1984 163),
  (389293, .union 1985 141), (324747, .union 1985 689), (128990, .union 1986 782), (419596, .union 1986 817), (11000000, .known 2047),
  (8839697, .known 2046), (8572424, .known 2045), (10000000, .known 2043), (10000000, .known 2031), (10000000, .known 1983),
  (1294040, .fixed 137 false), (1204949, .fixed 138 false), (1294040, .fixed 161 false), (1204949, .fixed 162 false), (1294040, .fixed 265 false),
  (1204949, .fixed 266 false), (1294040, .fixed 289 false), (1204949, .fixed 290 false), (1294040, .fixed 521 false), (1204949, .fixed 522 false),
  (1294040, .fixed 545 false), (1204949, .fixed 546 false), (1294040, .fixed 1033 false), (1204949, .fixed 1034 false), (1294040, .fixed 1057 false),
  (1204949, .fixed 1058 false), (2114242, .fixed 385 false), (2025152, .fixed 386 false), (2114242, .fixed 641 false), (2025152, .fixed 642 false),
  (2114242, .fixed 769 false), (2025152, .fixed 770 false), (2114242, .fixed 1153 false), (2025152, .fixed 1154 false), (2114242, .fixed 1281 false),
  (2025152, .fixed 1282 false), (2114242, .fixed 1537 false), (2025152, .fixed 1538 false), (931313, .fixed 392 false), (931313, .fixed 416 false),
  (931313, .fixed 648 false), (931313, .fixed 672 false), (931313, .fixed 776 false), (931313, .fixed 800 false), (931313, .fixed 1160 false),
  (931313, .fixed 1184 false), (931313, .fixed 1288 false), (931313, .fixed 1312 false), (931313, .fixed 1544 false), (931313, .fixed 1568 false),
  (1680808, .fixed 140 false), (1680808, .fixed 176 false), (1680808, .fixed 268 false), (1680808, .fixed 304 false), (1680808, .fixed 524 false),
  (1680808, .fixed 560 false), (1680808, .fixed 1036 false), (1680808, .fixed 1072 false), (2043535, .fixed 13 false), (1954444, .fixed 14 false),
  (2043535, .fixed 49 false), (1954444, .fixed 50 false), (2387879, .fixed 131 false), (2387879, .fixed 259 false), (2387879, .fixed 515 false),
  (2387879, .fixed 1027 false), (111111, .fixed 168 false), (111111, .fixed 296 false), (111111, .fixed 552 false), (111111, .fixed 1064 false),
  (1751515, .fixed 896 false), (1751515, .fixed 1408 false), (1751515, .fixed 1664 false), (1751515, .fixed 1792 false), (1567677, .fixed 11 false),
  (1567677, .fixed 35 false), (473838, .fixed 41 false), (384747, .fixed 42 false), (860606, .fixed 44 false), (860606, .fixed 56 false)]

def fiveTree40Node11 : ShapeUnsat 11 fiveTree40Shape fiveTree40Fix11 :=
  .leaf fiveTree40Combo11 (lpPass_from_binaryGeneric fiveTree40Shape (shapeKnown 11 fiveTree40Shape) fiveTree40Fix11
    fiveTree40Combo11 fiveTree40Slots fiveTree40Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree40Node11

end UnionClosedBoundary.FiniteMask
