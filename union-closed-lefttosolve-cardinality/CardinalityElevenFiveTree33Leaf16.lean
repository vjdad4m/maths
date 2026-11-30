import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree33Combo16 : ShapeLPCombo 11 := [
  (10, .score 0), (13, .score 1), (8, .score 2), (29, .score 4), (8, .score 6),
  (8, .score 7), (8, .score 8), (8, .score 9), (8, .score 10), (139, .union 28 19),
  (63, .union 89 19), (93, .union 92 19), (150, .union 135 19), (12, .union 153 19), (51, .union 154 19),
  (93, .union 156 19), (150, .union 195 19), (126, .union 197 19), (79, .union 198 19), (85, .union 199 19),
  (15, .union 220 19), (150, .union 263 19), (67, .union 281 71), (33, .union 282 7), (29, .union 284 216),
  (150, .union 323 19), (57, .union 325 19), (160, .union 326 19), (73, .union 327 19), (27, .union 344 7),
  (66, .union 344 197), (150, .union 387 19), (124, .union 389 19), (166, .union 390 19), (1, .union 391 325),
  (21, .union 404 31), (93, .union 408 198), (192, .union 449 19), (13, .union 450 19), (122, .union 450 25),
  (1, .union 450 29), (11, .union 450 389), (85, .union 451 19), (214, .union 452 19), (137, .union 453 19),
  (111, .union 454 19), (150, .union 519 19), (150, .union 579 19), (33, .union 581 19), (12, .union 581 327),
  (172, .union 582 19), (85, .union 583 19), (29, .union 643 27), (12, .union 643 450), (205, .union 646 19),
  (85, .union 647 19), (177, .union 705 19), (28, .union 706 19), (85, .union 707 19), (214, .union 708 19),
  (137, .union 709 19), (111, .union 710 19), (150, .union 771 19), (33, .union 773 19), (15, .union 773 604),
  (172, .union 774 19), (85, .union 775 19), (6, .union 796 464), (9, .union 796 472), (33, .union 833 19),
  (51, .union 833 391), (87, .union 833 540), (21, .union 833 660), (172, .union 834 19), (85, .union 835 19),
  (214, .union 836 19), (137, .union 837 19), (111, .union 838 19), (21, .union 848 773), (6, .union 856 472),
  (9, .union 856 664), (192, .union 897 19), (98, .union 898 19), (74, .union 898 325), (1, .union 899 600),
  (12, .union 899 645), (72, .union 899 792), (214, .union 900 19), (137, .union 901 19), (111, .union 902 19),
  (6, .union 912 348), (15, .union 920 325), (214, .union 960 19), (137, .union 961 19), (111, .union 962 19),
  (163, .union 964 19), (150, .union 1031 19), (57, .union 1049 389), (51, .union 1050 773), (82, .union 1052 643),
  (150, .union 1091 19), (99, .union 1093 19), (45, .union 1093 21), (48, .union 1093 706), (143, .union 1094 19),
  (49, .union 1095 19), (21, .union 1095 720), (21, .union 1108 391), (6, .union 1112 706), (150, .union 1155 19),
  (105, .union 1157 19), (87, .union 1157 1112), (100, .union 1158 19), (51, .union 1158 22), (21, .union 1158 212),
  (85, .union 1159 19), (93, .union 1176 581), (15, .union 1180 728), (42, .union 1217 19), (45, .union 1217 29),
  (51, .union 1217 30), (12, .union 1217 450), (12, .union 1217 643), (15, .union 1217 912), (15, .union 1217 1116),
  (163, .union 1218 19), (9, .union 1218 788), (85, .union 1219 19), (214, .union 1220 19), (137, .union 1221 19),
  (111, .union 1222 19), (9, .union 1232 348), (12, .union 1232 537), (15, .union 1240 464), (150, .union 1283 19),
  (33, .union 1285 19), (12, .union 1285 326), (12, .union 1285 391), (67, .union 1285 600), (68, .union 1285 706),
  (172, .union 1286 19), (85, .union 1287 19), (21, .union 1300 706), (33, .union 1345 19), (70, .union 1345 645),
  (82, .union 1345 664), (7, .union 1345 792), (172, .union 1346 19), (85, .union 1347 19), (214, .union 1348 19),
  (137, .union 1349 19), (111, .union 1350 19), (192, .union 1409 19), (98, .union 1410 19), (38, .union 1410 581),
  (21, .union 1410 1172), (15, .union 1410 1368), (51, .union 1411 538), (214, .union 1412 19), (137, .union 1413 19),
  (111, .union 1414 19), (6, .union 1424 390), (15, .union 1424 705), (15, .union 1432 1095), (214, .union 1472 19),
  (137, .union 1473 19), (6, .union 1474 31), (53, .union 1474 645), (15, .union 1474 668), (163, .union 1476 19),
  (49, .union 1477 31), (150, .union 1539 19), (192, .union 1541 19), (13, .union 1542 19), (106, .union 1542 26),
  (53, .union 1542 537), (85, .union 1543 19), (21, .union 1556 773), (51, .union 1560 773), (29, .union 1560 1094),
  (15, .union 1564 643), (192, .union 1601 19), (13, .union 1602 19), (51, .union 1602 90), (60, .union 1602 153),
  (49, .union 1602 645), (85, .union 1603 19), (214, .union 1604 19), (137, .union 1605 19), (111, .union 1606 19),
  (15, .union 1616 412), (6, .union 1616 537), (2, .union 1624 664), (13, .union 1624 788), (184, .union 1665 19),
  (9, .union 1665 89), (106, .union 1666 19), (44, .union 1666 71), (21, .union 1666 1360), (25, .union 1667 29),
  (21, .union 1667 340), (18, .union 1667 1474), (214, .union 1668 19), (137, .union 1669 19), (111, .union 1670 19),
  (6, .union 1680 540), (15, .union 1680 1308), (15, .union 1688 1049), (214, .union 1728 19), (137, .union 1729 19),
  (18, .union 1730 325), (93, .union 1730 1304), (163, .union 1732 19), (12, .union 1793 7), (180, .union 1793 19),
  (110, .union 1794 19), (62, .union 1794 284), (64, .union 1795 216), (21, .union 1795 596), (214, .union 1796 19),
  (137, .union 1797 19), (111, .union 1798 19), (21, .union 1808 21), (15, .union 1816 19), (214, .union 1856 19),
  (137, .union 1857 19), (111, .union 1858 19), (163, .union 1860 19), (24, .union 1861 71), (4, .union 1861 281),
  (20, .union 1861 1667), (19, .union 1862 1474), (214, .union 1920 19), (137, .union 1921 19), (111, .union 1922 19),
  (163, .union 1924 19), (49, .union 1925 19), (19, .union 1926 19), (163, .union 1984 19), (15, .union 1985 71),
  (34, .union 1985 1411), (17, .union 1986 282), (2, .union 1986 284), (80, .union 1988 7), (183, .union 2016 19),
  (27, .union 2017 325), (8, .union 2017 645), (13, .union 2017 1560), (14, .union 2018 792), (31, .union 2020 7),
  (16, .union 2020 581), (25, .union 2020 600), (11, .union 2020 1052), (1100, .known 2047), (783, .known 2046),
  (735, .known 2045), (833, .known 2043), (1000, .known 2039), (1000, .known 2015), (216, .fixed 193 false),
  (200, .fixed 194 false), (233, .fixed 196 false), (216, .fixed 321 false), (200, .fixed 322 false), (233, .fixed 324 false),
  (216, .fixed 385 false), (200, .fixed 386 false), (233, .fixed 388 false), (216, .fixed 577 false), (200, .fixed 578 false),
  (233, .fixed 580 false), (216, .fixed 641 false), (200, .fixed 642 false), (233, .fixed 644 false), (216, .fixed 769 false),
  (200, .fixed 770 false), (233, .fixed 772 false), (216, .fixed 1089 false), (200, .fixed 1090 false), (233, .fixed 1092 false),
  (216, .fixed 1153 false), (200, .fixed 1154 false), (233, .fixed 1156 false), (216, .fixed 1281 false), (200, .fixed 1282 false),
  (233, .fixed 1284 false), (216, .fixed 1537 false), (200, .fixed 1538 false), (233, .fixed 1540 false), (184, .fixed 67 false),
  (216, .fixed 69 false), (200, .fixed 70 false), (184, .fixed 131 false), (216, .fixed 133 false), (200, .fixed 134 false),
  (184, .fixed 259 false), (216, .fixed 261 false), (200, .fixed 262 false), (184, .fixed 515 false), (216, .fixed 517 false),
  (200, .fixed 518 false), (184, .fixed 1027 false), (216, .fixed 1029 false), (200, .fixed 1030 false), (67, .fixed 81 false),
  (51, .fixed 82 false), (83, .fixed 84 false), (67, .fixed 145 false), (51, .fixed 146 false), (83, .fixed 148 false),
  (67, .fixed 273 false), (51, .fixed 274 false), (83, .fixed 276 false), (67, .fixed 529 false), (51, .fixed 530 false),
  (83, .fixed 532 false), (67, .fixed 1041 false), (51, .fixed 1042 false), (83, .fixed 1044 false), (233, .fixed 448 false),
  (233, .fixed 704 false), (233, .fixed 832 false), (233, .fixed 896 false), (233, .fixed 1216 false), (233, .fixed 1344 false),
  (233, .fixed 1408 false), (233, .fixed 1600 false), (233, .fixed 1664 false), (233, .fixed 1792 false), (83, .fixed 208 false),
  (83, .fixed 336 false), (83, .fixed 400 false), (83, .fixed 592 false), (83, .fixed 656 false), (83, .fixed 784 false),
  (83, .fixed 1104 false), (83, .fixed 1168 false), (83, .fixed 1296 false), (83, .fixed 1552 false), (139, .fixed 88 false),
  (139, .fixed 152 false), (139, .fixed 280 false), (139, .fixed 536 false), (139, .fixed 1048 false), (16125, .fixed 19 true)]

def fiveTree33Node16 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix16 :=
  .leaf fiveTree33Combo16 (lpPass_from_binaryGeneric fiveTree33Shape (shapeKnown 11 fiveTree33Shape) fiveTree33Fix16
    fiveTree33Combo16 fiveTree33Slots fiveTree33Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree33Node16

end UnionClosedBoundary.FiniteMask
