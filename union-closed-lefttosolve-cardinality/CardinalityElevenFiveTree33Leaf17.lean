import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree33Combo17 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (34, .score 4), (13, .score 6),
  (10, .score 7), (7, .score 8), (7, .score 9), (7, .score 10), (14, .union 25 7),
  (57, .union 25 22), (1, .union 25 23), (57, .union 26 21), (11, .union 28 7), (57, .union 28 19),
  (113, .union 88 7), (6, .union 88 19), (6, .union 88 21), (6, .union 88 22), (66, .union 88 27),
  (66, .union 88 29), (66, .union 88 30), (75, .union 88 71), (218, .union 135 88), (51, .union 152 71),
  (15, .union 152 89), (15, .union 152 90), (15, .union 152 92), (84, .union 153 88), (84, .union 154 88),
  (45, .union 156 88), (166, .union 195 88), (166, .union 197 88), (166, .union 198 88), (240, .union 263 88),
  (110, .union 280 7), (17, .union 281 71), (48, .union 281 199), (1, .union 281 278), (1, .union 282 277),
  (65, .union 284 199), (1, .union 284 275), (188, .union 323 88), (188, .union 325 88), (188, .union 326 88),
  (76, .union 327 88), (218, .union 387 88), (218, .union 389 88), (218, .union 390 88), (176, .union 391 88),
  (45, .union 408 71), (166, .union 449 88), (166, .union 450 88), (113, .union 451 88), (166, .union 452 88),
  (113, .union 453 88), (113, .union 454 88), (25, .union 455 31), (40, .union 519 26), (198, .union 519 88),
  (187, .union 579 88), (187, .union 581 88), (187, .union 582 88), (138, .union 583 88), (217, .union 643 88),
  (217, .union 645 88), (217, .union 646 88), (174, .union 647 88), (165, .union 705 88), (165, .union 706 88),
  (111, .union 707 88), (165, .union 708 88), (111, .union 709 88), (111, .union 710 88), (28, .union 711 31),
  (198, .union 771 88), (198, .union 773 88), (40, .union 773 536), (238, .union 774 88), (201, .union 775 88),
  (187, .union 833 88), (187, .union 834 88), (138, .union 835 88), (187, .union 836 88), (138, .union 837 88),
  (40, .union 838 25), (97, .union 838 88), (217, .union 897 88), (217, .union 898 88), (174, .union 899 88),
  (217, .union 900 88), (174, .union 901 88), (174, .union 902 88), (165, .union 960 88), (111, .union 961 88),
  (111, .union 962 88), (111, .union 964 88), (16, .union 1031 28), (223, .union 1031 88), (7, .union 1048 31),
  (16, .union 1048 771), (50, .union 1052 327), (187, .union 1091 88), (187, .union 1093 88), (187, .union 1094 88),
  (113, .union 1095 88), (25, .union 1095 538), (14, .union 1112 327), (217, .union 1155 88), (217, .union 1157 88),
  (217, .union 1158 88), (174, .union 1159 88), (165, .union 1217 88), (165, .union 1218 88), (111, .union 1219 88),
  (165, .union 1220 88), (111, .union 1221 88), (111, .union 1222 88), (238, .union 1283 88), (238, .union 1285 88),
  (16, .union 1286 26), (198, .union 1286 88), (9, .union 1286 1048), (15, .union 1286 1052), (201, .union 1287 88),
  (187, .union 1345 88), (187, .union 1346 88), (97, .union 1347 88), (40, .union 1347 538), (187, .union 1348 88),
  (97, .union 1349 88), (40, .union 1349 792), (138, .union 1350 88), (217, .union 1409 88), (217, .union 1410 88),
  (174, .union 1411 88), (217, .union 1412 88), (174, .union 1413 88), (174, .union 1414 88), (165, .union 1472 88),
  (111, .union 1473 88), (24, .union 1474 771), (111, .union 1476 88), (28, .union 1477 31), (237, .union 1539 88),
  (227, .union 1541 88), (10, .union 1541 1048), (29, .union 1542 28), (208, .union 1542 88), (199, .union 1543 88),
  (185, .union 1601 88), (185, .union 1602 88), (101, .union 1603 88), (35, .union 1603 1474), (185, .union 1604 88),
  (112, .union 1605 88), (25, .union 1605 792), (131, .union 1606 88), (5, .union 1606 455), (215, .union 1665 88),
  (215, .union 1666 88), (172, .union 1667 88), (215, .union 1668 88), (172, .union 1669 88), (172, .union 1670 88),
  (101, .union 1671 31), (164, .union 1728 88), (109, .union 1729 88), (65, .union 1730 282), (44, .union 1730 1304),
  (109, .union 1732 88), (237, .union 1793 88), (233, .union 1794 88), (4, .union 1794 1048), (199, .union 1795 88),
  (237, .union 1796 88), (199, .union 1797 88), (199, .union 1798 88), (4, .union 1799 280), (65, .union 1799 537),
  (43, .union 1799 1176), (1, .union 1799 1304), (19, .union 1799 1560), (185, .union 1856 88), (101, .union 1857 88),
  (35, .union 1857 664), (106, .union 1858 88), (30, .union 1858 1049), (19, .union 1859 540), (39, .union 1859 1050),
  (101, .union 1860 88), (35, .union 1860 1049), (14, .union 1861 600), (44, .union 1861 1560), (12, .union 1862 344),
  (46, .union 1862 540), (215, .union 1920 88), (172, .union 1921 88), (172, .union 1922 88), (49, .union 1923 536),
  (8, .union 1923 664), (43, .union 1923 1048), (172, .union 1924 88), (101, .union 1925 88), (101, .union 1926 88),
  (109, .union 1984 88), (26, .union 1985 1474), (26, .union 1986 1050), (26, .union 1988 1474), (120, .union 2016 88),
  (3, .union 2017 344), (19, .union 2017 1048), (23, .union 2018 536), (3, .union 2020 1048), (20, .union 2020 1304),
  (1100, .known 2047), (848, .known 2046), (848, .known 2045), (848, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (191, .fixed 193 false), (191, .fixed 194 false), (191, .fixed 196 false), (208, .fixed 321 false),
  (208, .fixed 322 false), (208, .fixed 324 false), (231, .fixed 385 false), (231, .fixed 386 false), (231, .fixed 388 false),
  (207, .fixed 577 false), (207, .fixed 578 false), (207, .fixed 580 false), (230, .fixed 641 false), (230, .fixed 642 false),
  (230, .fixed 644 false), (247, .fixed 769 false), (247, .fixed 770 false), (247, .fixed 772 false), (207, .fixed 1089 false),
  (207, .fixed 1090 false), (207, .fixed 1092 false), (230, .fixed 1153 false), (230, .fixed 1154 false), (230, .fixed 1156 false),
  (247, .fixed 1281 false), (247, .fixed 1282 false), (247, .fixed 1284 false), (246, .fixed 1537 false), (246, .fixed 1538 false),
  (246, .fixed 1540 false), (208, .fixed 67 false), (208, .fixed 69 false), (208, .fixed 70 false), (231, .fixed 131 false),
  (231, .fixed 133 false), (231, .fixed 134 false), (248, .fixed 259 false), (248, .fixed 261 false), (248, .fixed 262 false),
  (247, .fixed 515 false), (247, .fixed 517 false), (247, .fixed 518 false), (247, .fixed 1027 false), (247, .fixed 1029 false),
  (247, .fixed 1030 false), (23, .fixed 81 false), (23, .fixed 82 false), (23, .fixed 84 false), (46, .fixed 145 false),
  (46, .fixed 146 false), (46, .fixed 148 false), (63, .fixed 273 false), (63, .fixed 274 false), (63, .fixed 276 false),
  (62, .fixed 529 false), (62, .fixed 530 false), (62, .fixed 532 false), (62, .fixed 1041 false), (62, .fixed 1042 false),
  (62, .fixed 1044 false), (191, .fixed 448 false), (190, .fixed 704 false), (207, .fixed 832 false), (230, .fixed 896 false),
  (190, .fixed 1216 false), (207, .fixed 1344 false), (230, .fixed 1408 false), (206, .fixed 1600 false), (229, .fixed 1664 false),
  (246, .fixed 1792 false), (6, .fixed 208 false), (23, .fixed 336 false), (46, .fixed 400 false), (22, .fixed 592 false),
  (45, .fixed 656 false), (62, .fixed 784 false), (22, .fixed 1104 false), (45, .fixed 1168 false), (62, .fixed 1296 false),
  (61, .fixed 1552 false), (21952, .fixed 88 true)]

def fiveTree33Node17 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix17 :=
  .leaf fiveTree33Combo17 (lpPass_from_binaryGeneric fiveTree33Shape (shapeKnown 11 fiveTree33Shape) fiveTree33Fix17
    fiveTree33Combo17 fiveTree33Slots fiveTree33Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree33Node17

end UnionClosedBoundary.FiniteMask
