import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree33Combo15 : ShapeLPCombo 11 := [
  (12, .score 0), (8, .score 1), (8, .score 2), (31, .score 4), (8, .score 6),
  (8, .score 7), (8, .score 8), (8, .score 9), (8, .score 10), (203, .union 25 7),
  (42, .union 28 27), (68, .union 71 28), (2, .union 71 29), (42, .union 89 30), (51, .union 90 25),
  (15, .union 90 28), (5, .union 90 29), (72, .union 92 25), (21, .union 93 26), (158, .union 135 25),
  (28, .union 153 29), (14, .union 153 30), (51, .union 154 25), (5, .union 154 29), (15, .union 154 30),
  (72, .union 156 25), (172, .union 195 25), (172, .union 197 25), (201, .union 198 25), (108, .union 199 25),
  (174, .union 263 25), (14, .union 281 135), (2, .union 282 157), (72, .union 282 216), (27, .union 284 71),
  (174, .union 323 25), (173, .union 325 25), (195, .union 326 25), (9, .union 326 26), (111, .union 327 25),
  (17, .union 344 157), (174, .union 387 25), (173, .union 389 25), (1, .union 389 26), (204, .union 390 25),
  (111, .union 391 25), (74, .union 408 71), (173, .union 449 25), (1, .union 449 26), (204, .union 450 25),
  (111, .union 451 25), (204, .union 452 25), (111, .union 453 25), (147, .union 454 25), (14, .union 455 31),
  (173, .union 519 25), (173, .union 579 25), (173, .union 581 25), (2, .union 581 26), (204, .union 582 25),
  (111, .union 583 25), (14, .union 600 31), (30, .union 643 537), (28, .union 645 26), (15, .union 645 600),
  (193, .union 646 25), (11, .union 646 26), (111, .union 647 25), (13, .union 664 157), (173, .union 705 25),
  (2, .union 705 26), (204, .union 706 25), (111, .union 707 25), (205, .union 708 25), (112, .union 709 25),
  (147, .union 710 25), (15, .union 711 31), (170, .union 771 25), (169, .union 773 25), (8, .union 773 26),
  (206, .union 774 25), (114, .union 775 25), (6, .union 792 645), (169, .union 833 25), (8, .union 833 26),
  (206, .union 834 25), (114, .union 835 25), (207, .union 836 25), (114, .union 837 25), (150, .union 838 25),
  (2, .union 848 788), (169, .union 897 25), (8, .union 897 26), (206, .union 898 25), (114, .union 899 25),
  (207, .union 900 25), (114, .union 901 25), (150, .union 902 25), (2, .union 912 540), (207, .union 960 25),
  (114, .union 961 25), (150, .union 962 25), (151, .union 964 25), (177, .union 1031 25), (3, .union 1049 157),
  (72, .union 1052 643), (172, .union 1091 25), (173, .union 1093 25), (202, .union 1094 25), (108, .union 1095 25),
  (1, .union 1112 325), (1, .union 1112 519), (52, .union 1112 645), (172, .union 1155 25), (173, .union 1157 25),
  (202, .union 1158 25), (108, .union 1159 25), (26, .union 1176 31), (7, .union 1176 771), (173, .union 1217 25),
  (202, .union 1218 25), (108, .union 1219 25), (202, .union 1220 25), (37, .union 1221 1049), (72, .union 1221 1050),
  (145, .union 1222 25), (173, .union 1283 25), (1, .union 1283 1112), (173, .union 1285 25), (2, .union 1285 26),
  (204, .union 1286 25), (111, .union 1287 25), (1, .union 1304 157), (73, .union 1304 645), (173, .union 1345 25),
  (2, .union 1345 26), (204, .union 1346 25), (111, .union 1347 25), (205, .union 1348 25), (112, .union 1349 25),
  (147, .union 1350 25), (173, .union 1409 25), (2, .union 1409 26), (204, .union 1410 25), (111, .union 1411 25),
  (205, .union 1412 25), (112, .union 1413 25), (147, .union 1414 25), (205, .union 1472 25), (112, .union 1473 25),
  (85, .union 1474 31), (61, .union 1474 643), (2, .union 1474 786), (148, .union 1476 25), (15, .union 1477 31),
  (173, .union 1539 25), (2, .union 1539 29), (172, .union 1541 25), (3, .union 1541 26), (205, .union 1542 25),
  (112, .union 1543 25), (9, .union 1560 31), (13, .union 1560 157), (1, .union 1560 579), (12, .union 1560 643),
  (172, .union 1601 25), (3, .union 1601 26), (205, .union 1602 25), (112, .union 1603 25), (205, .union 1604 25),
  (112, .union 1605 25), (148, .union 1606 25), (172, .union 1665 25), (3, .union 1665 26), (205, .union 1666 25),
  (112, .union 1667 25), (205, .union 1668 25), (112, .union 1669 25), (148, .union 1670 25), (15, .union 1671 31),
  (205, .union 1728 25), (112, .union 1729 25), (31, .union 1730 281), (27, .union 1730 284), (45, .union 1730 600),
  (15, .union 1730 792), (29, .union 1730 1560), (149, .union 1732 25), (169, .union 1793 25), (6, .union 1793 26),
  (3, .union 1793 1176), (207, .union 1794 25), (114, .union 1795 25), (207, .union 1796 25), (115, .union 1797 25),
  (151, .union 1798 25), (2, .union 1799 1049), (16, .union 1799 1112), (3, .union 1808 26), (207, .union 1856 25),
  (115, .union 1857 25), (151, .union 1858 25), (19, .union 1859 538), (151, .union 1860 25), (19, .union 1861 284),
  (48, .union 1862 664), (14, .union 1862 792), (207, .union 1920 25), (115, .union 1921 25), (151, .union 1922 25),
  (19, .union 1923 1176), (151, .union 1924 25), (19, .union 1925 25), (61, .union 1926 25), (151, .union 1984 25),
  (19, .union 1985 538), (15, .union 1986 537), (36, .union 1986 538), (11, .union 1986 1560), (26, .union 1988 540),
  (36, .union 1988 792), (170, .union 2016 25), (14, .union 2017 664), (57, .union 2018 344), (6, .union 2018 792),
  (46, .union 2020 540), (18, .union 2020 1176), (1100, .known 2047), (757, .known 2046), (825, .known 2045),
  (826, .known 2043), (1000, .known 2039), (1000, .known 2015), (203, .fixed 193 false), (226, .fixed 194 false),
  (226, .fixed 196 false), (205, .fixed 321 false), (228, .fixed 322 false), (228, .fixed 324 false), (205, .fixed 385 false),
  (228, .fixed 386 false), (228, .fixed 388 false), (205, .fixed 577 false), (228, .fixed 578 false), (228, .fixed 580 false),
  (205, .fixed 641 false), (228, .fixed 642 false), (228, .fixed 644 false), (207, .fixed 769 false), (230, .fixed 770 false),
  (230, .fixed 772 false), (203, .fixed 1089 false), (226, .fixed 1090 false), (226, .fixed 1092 false), (203, .fixed 1153 false),
  (226, .fixed 1154 false), (226, .fixed 1156 false), (205, .fixed 1281 false), (228, .fixed 1282 false), (228, .fixed 1284 false),
  (206, .fixed 1537 false), (228, .fixed 1538 false), (229, .fixed 1540 false), (203, .fixed 67 false), (203, .fixed 69 false),
  (226, .fixed 70 false), (203, .fixed 131 false), (203, .fixed 133 false), (226, .fixed 134 false), (204, .fixed 259 false),
  (205, .fixed 261 false), (228, .fixed 262 false), (205, .fixed 515 false), (205, .fixed 517 false), (228, .fixed 518 false),
  (203, .fixed 1027 false), (203, .fixed 1029 false), (226, .fixed 1030 false), (44, .fixed 81 false), (67, .fixed 82 false),
  (67, .fixed 84 false), (44, .fixed 145 false), (67, .fixed 146 false), (67, .fixed 148 false), (46, .fixed 273 false),
  (68, .fixed 274 false), (69, .fixed 276 false), (46, .fixed 529 false), (69, .fixed 530 false), (69, .fixed 532 false),
  (44, .fixed 1041 false), (67, .fixed 1042 false), (67, .fixed 1044 false), (228, .fixed 448 false), (228, .fixed 704 false),
  (230, .fixed 832 false), (230, .fixed 896 false), (226, .fixed 1216 false), (228, .fixed 1344 false), (228, .fixed 1408 false),
  (229, .fixed 1600 false), (229, .fixed 1664 false), (230, .fixed 1792 false), (67, .fixed 208 false), (69, .fixed 336 false),
  (69, .fixed 400 false), (69, .fixed 592 false), (69, .fixed 656 false), (71, .fixed 784 false), (67, .fixed 1104 false),
  (67, .fixed 1168 false), (69, .fixed 1296 false), (69, .fixed 1552 false), (125, .fixed 88 false), (125, .fixed 152 false),
  (127, .fixed 280 false), (127, .fixed 536 false), (125, .fixed 1048 false), (43, .fixed 19 false), (44, .fixed 21 false),
  (67, .fixed 22 false), (19888, .fixed 25 true)]

def fiveTree33Node15 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix15 :=
  .leaf fiveTree33Combo15 (lpPass_from_binaryGeneric fiveTree33Shape (shapeKnown 11 fiveTree33Shape) fiveTree33Fix15
    fiveTree33Combo15 fiveTree33Slots fiveTree33Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree33Node15

end UnionClosedBoundary.FiniteMask
