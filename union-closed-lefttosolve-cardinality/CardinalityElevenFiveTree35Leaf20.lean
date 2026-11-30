import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo20 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (7, .score 2), (23, .score 4), (9, .score 5),
  (7, .score 7), (7, .score 8), (7, .score 9), (7, .score 10), (54, .union 19 7),
  (145, .union 37 19), (65, .union 49 19), (5, .union 50 19), (29, .union 52 19), (3, .union 53 19),
  (96, .union 56 19), (56, .union 56 21), (8, .union 56 22), (14, .union 57 22), (14, .union 57 39),
  (141, .union 60 19), (49, .union 61 19), (91, .union 135 19), (19, .union 149 19), (19, .union 150 19),
  (50, .union 163 19), (3, .union 163 56), (148, .union 165 19), (91, .union 166 19), (57, .union 166 52),
  (121, .union 176 19), (3, .union 177 19), (3, .union 178 19), (75, .union 180 19), (141, .union 184 19),
  (81, .union 188 19), (91, .union 263 19), (56, .union 291 19), (121, .union 293 19), (148, .union 294 19),
  (121, .union 304 19), (45, .union 308 19), (27, .union 308 293), (3, .union 308 306), (141, .union 312 19),
  (81, .union 316 19), (91, .union 387 19), (163, .union 389 19), (128, .union 390 19), (19, .union 401 19),
  (19, .union 402 19), (134, .union 417 19), (105, .union 418 19), (220, .union 420 19), (88, .union 421 19),
  (88, .union 422 19), (75, .union 432 19), (81, .union 440 19), (91, .union 519 19), (19, .union 533 19),
  (19, .union 534 19), (50, .union 547 19), (25, .union 547 418), (148, .union 549 19), (91, .union 550 19),
  (121, .union 560 19), (3, .union 561 19), (3, .union 562 19), (75, .union 564 19), (141, .union 568 19),
  (77, .union 570 19), (81, .union 572 19), (91, .union 643 19), (163, .union 645 19), (121, .union 646 19),
  (42, .union 646 550), (7, .union 647 19), (19, .union 657 19), (19, .union 658 19), (146, .union 673 19),
  (93, .union 674 19), (220, .union 676 19), (88, .union 677 19), (171, .union 678 19), (75, .union 688 19),
  (81, .union 696 19), (91, .union 771 19), (163, .union 773 19), (108, .union 774 19), (55, .union 774 22),
  (19, .union 775 19), (19, .union 785 19), (67, .union 786 19), (2, .union 788 673), (91, .union 801 19),
  (148, .union 802 19), (220, .union 804 19), (88, .union 805 19), (88, .union 806 19), (75, .union 816 19),
  (81, .union 824 19), (246, .union 896 19), (26, .union 897 19), (91, .union 897 660), (27, .union 897 674),
  (52, .union 898 801), (19, .union 899 19), (236, .union 900 19), (108, .union 901 19), (108, .union 902 19),
  (4, .union 912 801), (2, .union 916 19), (17, .union 916 277), (220, .union 928 19), (88, .union 929 19),
  (88, .union 930 19), (177, .union 932 19), (91, .union 1031 19), (19, .union 1045 19), (19, .union 1046 19),
  (56, .union 1059 19), (19, .union 1059 897), (148, .union 1061 19), (148, .union 1062 19), (121, .union 1072 19),
  (19, .union 1076 19), (16, .union 1076 390), (13, .union 1076 647), (28, .union 1076 674), (141, .union 1080 19),
  (81, .union 1084 19), (91, .union 1155 19), (124, .union 1157 19), (21, .union 1157 21), (19, .union 1157 788),
  (163, .union 1158 19), (3, .union 1159 19), (19, .union 1169 19), (19, .union 1170 19), (148, .union 1185 19),
  (148, .union 1186 19), (220, .union 1188 19), (88, .union 1189 19), (88, .union 1190 19), (19, .union 1200 19),
  (81, .union 1208 19), (91, .union 1283 19), (163, .union 1285 19), (128, .union 1286 19), (19, .union 1287 35),
  (34, .union 1300 898), (57, .union 1300 1200), (148, .union 1313 19), (91, .union 1314 19), (220, .union 1316 19),
  (88, .union 1317 19), (88, .union 1318 19), (75, .union 1328 19), (81, .union 1336 19), (13, .union 1408 7),
  (201, .union 1408 19), (31, .union 1408 35), (163, .union 1409 38), (90, .union 1410 19), (32, .union 1410 37),
  (12, .union 1410 39), (18, .union 1410 418), (235, .union 1412 19), (108, .union 1413 19), (91, .union 1414 19),
  (16, .union 1414 912), (71, .union 1424 788), (2, .union 1424 1298), (19, .union 1424 1314), (19, .union 1428 19),
  (220, .union 1440 19), (88, .union 1441 19), (107, .union 1442 19), (177, .union 1444 19), (91, .union 1539 19),
  (149, .union 1541 19), (14, .union 1541 38), (142, .union 1542 19), (22, .union 1542 163), (19, .union 1543 390),
  (19, .union 1553 912), (19, .union 1554 404), (14, .union 1556 550), (77, .union 1556 898), (112, .union 1569 19),
  (35, .union 1569 912), (148, .union 1570 19), (220, .union 1572 19), (88, .union 1573 19), (88, .union 1574 19),
  (54, .union 1584 19), (21, .union 1584 1314), (81, .union 1592 19), (66, .union 1664 7), (19, .union 1664 278),
  (19, .union 1664 291), (3, .union 1664 305), (19, .union 1664 391), (3, .union 1664 1073), (3, .union 1664 1074),
  (16, .union 1664 1159), (36, .union 1664 1286), (19, .union 1664 1297), (19, .union 1664 1411), (163, .union 1665 19),
  (128, .union 1666 19), (36, .union 1666 52), (19, .union 1667 35), (236, .union 1668 19), (96, .union 1669 19),
  (12, .union 1669 1410), (102, .union 1670 19), (5, .union 1670 912), (41, .union 1680 57), (32, .union 1680 58),
  (2, .union 1680 277), (17, .union 1680 1314), (19, .union 1684 19), (220, .union 1696 19), (88, .union 1697 19),
  (88, .union 1698 19), (177, .union 1700 19), (128, .union 1792 19), (49, .union 1792 39), (60, .union 1792 50),
  (9, .union 1792 56), (163, .union 1793 19), (72, .union 1794 404), (91, .union 1794 1172), (19, .union 1795 1664),
  (236, .union 1796 19), (108, .union 1797 19), (102, .union 1798 19), (6, .union 1798 1664), (51, .union 1808 35),
  (3, .union 1808 54), (37, .union 1808 58), (8, .union 1812 19), (11, .union 1812 912), (220, .union 1824 19),
  (88, .union 1825 19), (88, .union 1826 19), (177, .union 1828 19), (219, .union 1920 19), (17, .union 1920 1298),
  (108, .union 1921 19), (108, .union 1922 19), (196, .union 1924 19), (23, .union 1925 19), (64, .union 1926 19),
  (19, .union 1936 19), (177, .union 1952 19), (105, .union 1956 19), (277, .union 1984 19), (118, .union 1985 19),
  (118, .union 1986 19), (223, .union 1988 19), (19, .union 1990 787), (14, .union 2000 417), (200, .union 2016 19),
  (1100, .known 2047), (677, .known 2046), (677, .known 2045), (846, .known 2043), (1000, .known 2039),
  (1000, .known 1983), (77, .fixed 145 false), (77, .fixed 146 false), (133, .fixed 148 false), (177, .fixed 161 false),
  (177, .fixed 162 false), (234, .fixed 164 false), (77, .fixed 273 false), (77, .fixed 274 false), (133, .fixed 276 false),
  (177, .fixed 289 false), (177, .fixed 290 false), (234, .fixed 292 false), (77, .fixed 529 false), (77, .fixed 530 false),
  (133, .fixed 532 false), (177, .fixed 545 false), (177, .fixed 546 false), (234, .fixed 548 false), (77, .fixed 1041 false),
  (77, .fixed 1042 false), (133, .fixed 1044 false), (177, .fixed 1057 false), (177, .fixed 1058 false), (234, .fixed 1060 false),
  (190, .fixed 385 false), (190, .fixed 386 false), (246, .fixed 388 false), (190, .fixed 641 false), (190, .fixed 642 false),
  (246, .fixed 644 false), (190, .fixed 769 false), (190, .fixed 770 false), (246, .fixed 772 false), (190, .fixed 1153 false),
  (190, .fixed 1154 false), (246, .fixed 1156 false), (190, .fixed 1281 false), (190, .fixed 1282 false), (246, .fixed 1284 false),
  (190, .fixed 1537 false), (190, .fixed 1538 false), (246, .fixed 1540 false), (133, .fixed 131 false), (190, .fixed 133 false),
  (190, .fixed 134 false), (133, .fixed 259 false), (190, .fixed 261 false), (190, .fixed 262 false), (133, .fixed 515 false),
  (190, .fixed 517 false), (190, .fixed 518 false), (133, .fixed 1027 false), (190, .fixed 1029 false), (190, .fixed 1030 false),
  (133, .fixed 400 false), (234, .fixed 416 false), (133, .fixed 656 false), (234, .fixed 672 false), (133, .fixed 784 false),
  (234, .fixed 800 false), (133, .fixed 1168 false), (234, .fixed 1184 false), (133, .fixed 1296 false), (234, .fixed 1312 false),
  (133, .fixed 1552 false), (234, .fixed 1568 false), (18531, .fixed 19 true)]

def fiveTree35Node20 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix20 :=
  .leaf fiveTree35Combo20 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix20
    fiveTree35Combo20 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node20

end UnionClosedBoundary.FiniteMask
