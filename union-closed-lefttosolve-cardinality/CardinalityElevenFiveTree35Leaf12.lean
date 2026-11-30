import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo12 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (14, .score 4), (14, .score 5),
  (11, .score 7), (11, .score 8), (11, .score 9), (11, .score 10), (2, .union 57 54),
  (16, .union 58 53), (154, .union 135 57), (66, .union 178 53), (20, .union 184 39), (45, .union 184 54),
  (23, .union 188 151), (88, .union 263 60), (66, .union 263 180), (66, .union 306 186), (41, .union 312 188),
  (45, .union 314 305), (66, .union 389 312), (69, .union 389 313), (24, .union 391 314), (46, .union 519 440),
  (23, .union 535 62), (1, .union 562 167), (17, .union 562 387), (47, .union 562 432), (69, .union 568 316),
  (8, .union 569 387), (62, .union 569 519), (69, .union 570 390), (66, .union 643 390), (69, .union 643 572),
  (28, .union 646 561), (25, .union 647 391), (6, .union 775 39), (41, .union 816 696), (13, .union 898 23),
  (20, .union 898 551), (46, .union 900 824), (8, .union 912 771), (10, .union 1031 295), (106, .union 1031 897),
  (23, .union 1047 279), (22, .union 1063 771), (22, .union 1073 773), (17, .union 1073 775), (10, .union 1073 897),
  (16, .union 1073 901), (66, .union 1074 645), (66, .union 1076 645), (37, .union 1080 561), (3, .union 1080 645),
  (107, .union 1080 646), (105, .union 1155 771), (113, .union 1157 773), (75, .union 1158 774), (22, .union 1283 167),
  (69, .union 1283 185), (3, .union 1283 551), (60, .union 1285 774), (6, .union 1285 816), (69, .union 1285 1081),
  (43, .union 1286 898), (64, .union 1286 912), (28, .union 1286 1084), (1, .union 1287 1063), (30, .union 1287 1155),
  (22, .union 1287 1157), (116, .union 1409 23), (103, .union 1410 39), (69, .union 1412 1082), (41, .union 1412 1084),
  (18, .union 1413 688), (13, .union 1413 1031), (5, .union 1414 696), (26, .union 1414 1031), (72, .union 1424 928),
  (12, .union 1440 901), (60, .union 1440 1158), (70, .union 1539 900), (19, .union 1539 1200), (46, .union 1539 1336),
  (31, .union 1541 775), (41, .union 1541 898), (31, .union 1541 899), (31, .union 1541 902), (2, .union 1541 1208),
  (54, .union 1542 1159), (44, .union 1542 1208), (54, .union 1543 564), (18, .union 1584 305), (29, .union 1584 647),
  (46, .union 1592 519), (13, .union 1665 295), (47, .union 1665 1328), (13, .union 1665 1410), (6, .union 1665 1412),
  (37, .union 1665 1542), (32, .union 1666 60), (66, .union 1666 177), (12, .union 1666 564), (6, .union 1666 568),
  (31, .union 1667 58), (70, .union 1668 51), (46, .union 1668 60), (31, .union 1669 58), (2, .union 1670 305),
  (29, .union 1670 688), (31, .union 1680 58), (41, .union 1680 1283), (3, .union 1696 54), (38, .union 1696 387),
  (3, .union 1793 186), (6, .union 1793 188), (66, .union 1793 308), (41, .union 1793 312), (83, .union 1794 184),
  (3, .union 1794 901), (31, .union 1794 1696), (10, .union 1795 57), (20, .union 1795 59), (18, .union 1796 58),
  (59, .union 1796 59), (38, .union 1796 62), (3, .union 1797 53), (28, .union 1797 1200), (31, .union 1798 62),
  (72, .union 1808 568), (7, .union 1824 51), (34, .union 1824 54), (31, .union 1824 1411), (13, .union 1920 59),
  (85, .union 1920 61), (8, .union 1921 51), (8, .union 1922 58), (8, .union 1924 61), (31, .union 1984 58),
  (71, .union 1984 387), (5, .union 1984 391), (1100, .known 2047), (809, .known 2046), (809, .known 2045),
  (809, .known 2043), (1000, .known 2039), (1000, .known 1983), (160, .fixed 145 false), (160, .fixed 146 false),
  (160, .fixed 148 false), (160, .fixed 161 false), (160, .fixed 162 false), (160, .fixed 164 false), (160, .fixed 273 false),
  (160, .fixed 274 false), (160, .fixed 276 false), (160, .fixed 289 false), (160, .fixed 290 false), (160, .fixed 292 false),
  (160, .fixed 529 false), (160, .fixed 530 false), (160, .fixed 532 false), (160, .fixed 545 false), (160, .fixed 546 false),
  (160, .fixed 548 false), (160, .fixed 1041 false), (160, .fixed 1042 false), (160, .fixed 1044 false), (160, .fixed 1057 false),
  (160, .fixed 1058 false), (160, .fixed 1060 false), (180, .fixed 385 false), (180, .fixed 386 false), (180, .fixed 388 false),
  (180, .fixed 641 false), (180, .fixed 642 false), (180, .fixed 644 false), (180, .fixed 769 false), (180, .fixed 770 false),
  (180, .fixed 772 false), (180, .fixed 1153 false), (180, .fixed 1154 false), (180, .fixed 1156 false), (180, .fixed 1281 false),
  (180, .fixed 1282 false), (180, .fixed 1284 false), (180, .fixed 1537 false), (180, .fixed 1538 false), (180, .fixed 1540 false),
  (194, .fixed 131 false), (194, .fixed 133 false), (194, .fixed 134 false), (194, .fixed 259 false), (194, .fixed 261 false),
  (194, .fixed 262 false), (194, .fixed 515 false), (194, .fixed 517 false), (194, .fixed 518 false), (194, .fixed 1027 false),
  (194, .fixed 1029 false), (194, .fixed 1030 false), (145, .fixed 400 false), (145, .fixed 416 false), (145, .fixed 656 false),
  (145, .fixed 672 false), (145, .fixed 784 false), (145, .fixed 800 false), (145, .fixed 1168 false), (145, .fixed 1184 false),
  (145, .fixed 1296 false), (145, .fixed 1312 false), (145, .fixed 1552 false), (145, .fixed 1568 false), (175, .fixed 19 false),
  (175, .fixed 21 false), (175, .fixed 22 false), (175, .fixed 35 false), (175, .fixed 37 false), (175, .fixed 38 false),
  (165, .fixed 896 false), (165, .fixed 1408 false), (165, .fixed 1664 false), (165, .fixed 1792 false), (126, .fixed 176 false),
  (126, .fixed 304 false), (126, .fixed 560 false), (126, .fixed 1072 false), (141, .fixed 49 false), (141, .fixed 50 false),
  (141, .fixed 52 false), (209, .fixed 7 false), (204, .fixed 56 false), (91, .fixed 401 false), (91, .fixed 402 false),
  (91, .fixed 404 false), (91, .fixed 417 false), (91, .fixed 418 false), (91, .fixed 420 false), (91, .fixed 657 false),
  (91, .fixed 658 false), (91, .fixed 660 false), (91, .fixed 673 false), (91, .fixed 674 false), (91, .fixed 676 false),
  (91, .fixed 785 false), (91, .fixed 786 false), (91, .fixed 788 false), (91, .fixed 801 false), (91, .fixed 802 false),
  (91, .fixed 804 false), (91, .fixed 1169 false), (91, .fixed 1170 false), (91, .fixed 1172 false), (91, .fixed 1185 false),
  (91, .fixed 1186 false), (91, .fixed 1188 false), (91, .fixed 1297 false), (91, .fixed 1298 false), (91, .fixed 1300 false),
  (91, .fixed 1313 false), (91, .fixed 1314 false), (91, .fixed 1316 false), (91, .fixed 1553 false), (91, .fixed 1554 false),
  (91, .fixed 1556 false), (91, .fixed 1569 false), (91, .fixed 1570 false), (91, .fixed 1572 false), (110, .fixed 147 false),
  (110, .fixed 149 false), (110, .fixed 150 false), (110, .fixed 163 false), (110, .fixed 165 false), (110, .fixed 166 false),
  (110, .fixed 275 false), (110, .fixed 277 false), (110, .fixed 278 false), (110, .fixed 291 false), (110, .fixed 293 false),
  (110, .fixed 294 false), (110, .fixed 531 false), (110, .fixed 533 false), (110, .fixed 534 false), (110, .fixed 547 false),
  (110, .fixed 549 false), (110, .fixed 550 false), (110, .fixed 1043 false), (110, .fixed 1045 false), (110, .fixed 1046 false),
  (110, .fixed 1059 false), (110, .fixed 1061 false), (110, .fixed 1062 false)]

def fiveTree35Node12 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix12 :=
  .leaf fiveTree35Combo12 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix12
    fiveTree35Combo12 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node12

end UnionClosedBoundary.FiniteMask
