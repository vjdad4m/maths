import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo12 : ShapeLPCombo 11 := [
  (16, .score 0), (6, .score 1), (6, .score 2), (19, .score 4), (19, .score 5),
  (9, .score 6), (9, .score 8), (9, .score 9), (9, .score 10), (83, .union 49 23),
  (83, .union 49 39), (36, .union 50 49), (3, .union 71 23), (174, .union 71 49), (95, .union 82 49),
  (35, .union 82 52), (57, .union 83 49), (121, .union 84 49), (85, .union 102 49), (30, .union 116 49),
  (80, .union 120 49), (26, .union 122 49), (26, .union 124 49), (179, .union 263 49), (59, .union 275 49),
  (59, .union 277 49), (77, .union 278 49), (77, .union 278 81), (57, .union 291 49), (57, .union 293 49),
  (2, .union 294 39), (32, .union 294 54), (39, .union 294 82), (68, .union 304 100), (32, .union 306 49),
  (32, .union 308 49), (150, .union 323 49), (150, .union 325 49), (245, .union 326 49), (111, .union 327 49),
  (10, .union 336 49), (36, .union 336 85), (29, .union 337 49), (91, .union 338 49), (26, .union 340 49),
  (142, .union 352 49), (3, .union 352 101), (58, .union 354 49), (123, .union 356 49), (79, .union 358 49),
  (3, .union 368 49), (17, .union 519 49), (34, .union 519 338), (28, .union 519 354), (53, .union 531 49),
  (53, .union 533 49), (128, .union 534 49), (6, .union 534 519), (52, .union 547 49), (52, .union 549 49),
  (119, .union 550 49), (28, .union 550 50), (27, .union 562 49), (49, .union 564 49), (144, .union 579 49),
  (73, .union 581 49), (240, .union 582 49), (105, .union 583 49), (35, .union 592 49), (14, .union 593 49),
  (110, .union 594 49), (10, .union 594 593), (119, .union 596 49), (74, .union 598 49), (142, .union 608 49),
  (52, .union 610 49), (114, .union 612 49), (25, .union 614 49), (56, .union 769 49), (238, .union 770 49),
  (99, .union 771 340), (7, .union 771 610), (212, .union 772 49), (59, .union 773 610), (238, .union 774 49),
  (4, .union 774 612), (97, .union 775 49), (133, .union 784 49), (26, .union 785 772), (34, .union 786 49),
  (72, .union 786 581), (18, .union 788 609), (31, .union 790 49), (15, .union 790 84), (31, .union 790 614),
  (108, .union 800 592), (32, .union 802 49), (46, .union 802 773), (92, .union 804 49), (75, .union 806 49),
  (215, .union 832 49), (117, .union 833 49), (212, .union 834 49), (71, .union 835 49), (212, .union 836 49),
  (71, .union 837 49), (188, .union 838 49), (41, .union 850 773), (41, .union 852 771), (13, .union 864 49),
  (77, .union 864 519), (30, .union 868 866), (15, .union 1031 534), (42, .union 1031 802), (92, .union 1031 848),
  (59, .union 1043 49), (59, .union 1045 49), (104, .union 1046 49), (32, .union 1046 50), (18, .union 1046 804),
  (57, .union 1059 49), (57, .union 1061 49), (153, .union 1062 49), (75, .union 1072 336), (32, .union 1074 49),
  (32, .union 1076 49), (147, .union 1091 49), (51, .union 1093 49), (99, .union 1093 788), (245, .union 1094 49),
  (111, .union 1095 49), (147, .union 1104 49), (4, .union 1105 788), (25, .union 1105 801), (125, .union 1106 49),
  (125, .union 1108 49), (79, .union 1110 49), (2, .union 1110 519), (38, .union 1120 49), (108, .union 1120 769),
  (27, .union 1122 49), (37, .union 1122 99), (21, .union 1122 294), (123, .union 1124 49), (7, .union 1126 304),
  (56, .union 1126 342), (10, .union 1126 804), (96, .union 1281 49), (28, .union 1281 1121), (18, .union 1281 1122),
  (242, .union 1282 49), (91, .union 1283 86), (31, .union 1283 101), (2, .union 1283 1136), (242, .union 1284 49),
  (26, .union 1285 49), (57, .union 1285 112), (247, .union 1286 49), (114, .union 1287 49), (23, .union 1296 98),
  (20, .union 1296 1122), (31, .union 1297 100), (92, .union 1298 7), (35, .union 1298 97), (28, .union 1300 1283),
  (33, .union 1300 1285), (25, .union 1302 342), (86, .union 1312 49), (26, .union 1312 336), (35, .union 1312 1285),
  (30, .union 1313 100), (11, .union 1314 7), (54, .union 1314 49), (28, .union 1316 49), (3, .union 1316 100),
  (65, .union 1316 1300), (71, .union 1318 49), (11, .union 1318 775), (219, .union 1344 49), (119, .union 1345 49),
  (3, .union 1345 55), (218, .union 1346 49), (78, .union 1347 49), (218, .union 1348 49), (78, .union 1349 49),
  (194, .union 1350 49), (18, .union 1360 99), (24, .union 1360 1316), (47, .union 1362 49), (47, .union 1364 49),
  (28, .union 1376 353), (37, .union 1376 354), (6, .union 1376 1126), (83, .union 1378 49), (49, .union 1380 49),
  (129, .union 1537 49), (35, .union 1537 1296), (157, .union 1538 49), (34, .union 1538 100), (47, .union 1538 1314),
  (146, .union 1539 49), (238, .union 1540 49), (65, .union 1541 49), (242, .union 1542 49), (107, .union 1543 49),
  (144, .union 1552 98), (26, .union 1553 1296), (32, .union 1554 84), (28, .union 1554 294), (16, .union 1554 614),
  (9, .union 1554 868), (107, .union 1556 7), (14, .union 1556 1314), (77, .union 1558 49), (60, .union 1568 49),
  (58, .union 1568 97), (26, .union 1568 1281), (25, .union 1569 1376), (31, .union 1570 294), (9, .union 1570 866),
  (58, .union 1570 1302), (17, .union 1572 81), (21, .union 1572 85), (56, .union 1572 1360), (14, .union 1574 49),
  (61, .union 1574 86), (215, .union 1600 49), (117, .union 1601 49), (212, .union 1602 49), (71, .union 1603 49),
  (212, .union 1604 49), (71, .union 1605 49), (188, .union 1606 49), (21, .union 1616 101), (66, .union 1616 102),
  (5, .union 1616 1316), (36, .union 1618 800), (5, .union 1618 1572), (41, .union 1620 49), (13, .union 1632 49),
  (9, .union 1632 519), (32, .union 1632 560), (30, .union 1632 1031), (1, .union 1632 1136), (5, .union 1632 1328),
  (16, .union 1634 786), (23, .union 1634 1541), (39, .union 1636 560), (217, .union 1792 49), (48, .union 1793 55),
  (12, .union 1793 784), (3, .union 1793 1091), (36, .union 1793 1554), (22, .union 1793 1570), (215, .union 1794 49),
  (74, .union 1795 49), (215, .union 1796 49), (74, .union 1797 49), (190, .union 1798 49), (94, .union 1808 49),
  (44, .union 1810 49), (44, .union 1812 49), (32, .union 1824 49), (61, .union 1824 52), (89, .union 1826 49),
  (42, .union 1828 49), (185, .union 1856 49), (38, .union 1857 49), (155, .union 1858 49), (155, .union 1860 49),
  (8, .union 1872 49), (6, .union 1888 49), (264, .union 1920 49), (108, .union 1921 49), (5, .union 1921 609),
  (21, .union 1921 1572), (251, .union 1922 49), (78, .union 1923 49), (251, .union 1924 49), (78, .union 1925 49),
  (216, .union 1926 49), (16, .union 1936 112), (30, .union 1936 114), (58, .union 1936 1541), (42, .union 1938 49),
  (42, .union 1940 49), (30, .union 1952 49), (28, .union 1952 54), (44, .union 1952 1296), (40, .union 1954 49),
  (40, .union 1956 49), (215, .union 1984 49), (36, .union 1985 49), (174, .union 1986 49), (174, .union 1988 49),
  (1100, .known 2047), (662, .known 2046), (884, .known 2045), (884, .known 2043), (1000, .known 2039),
  (1000, .known 1919), (95, .fixed 273 false), (170, .fixed 274 false), (170, .fixed 276 false), (94, .fixed 289 false),
  (168, .fixed 290 false), (168, .fixed 292 false), (166, .fixed 321 false), (240, .fixed 322 false), (240, .fixed 324 false),
  (91, .fixed 529 false), (165, .fixed 530 false), (165, .fixed 532 false), (90, .fixed 545 false), (164, .fixed 546 false),
  (164, .fixed 548 false), (162, .fixed 577 false), (236, .fixed 578 false), (236, .fixed 580 false), (95, .fixed 1041 false),
  (170, .fixed 1042 false), (170, .fixed 1044 false), (94, .fixed 1057 false), (168, .fixed 1058 false), (168, .fixed 1060 false),
  (166, .fixed 1089 false), (240, .fixed 1090 false), (240, .fixed 1092 false), (117, .fixed 19 false), (117, .fixed 21 false),
  (191, .fixed 22 false), (116, .fixed 35 false), (116, .fixed 37 false), (190, .fixed 38 false), (187, .fixed 67 false),
  (187, .fixed 69 false), (261, .fixed 70 false), (189, .fixed 259 false), (189, .fixed 261 false), (263, .fixed 262 false),
  (185, .fixed 515 false), (185, .fixed 517 false), (259, .fixed 518 false), (189, .fixed 1027 false), (189, .fixed 1029 false),
  (263, .fixed 1030 false), (17399, .fixed 49 true)]

def fiveTree36Node12 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix12 :=
  .leaf fiveTree36Combo12 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix12
    fiveTree36Combo12 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node12

end UnionClosedBoundary.FiniteMask
