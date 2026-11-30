import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo10 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (29, .score 3), (11, .score 5), (16, .score 6),
  (11, .score 8), (8, .score 9), (9, .score 10), (85, .union 76 35), (99, .union 97 13),
  (38, .union 97 46), (71, .union 98 14), (46, .union 98 15), (23, .union 98 77), (23, .union 99 11),
  (39, .union 99 13), (11, .union 104 67), (61, .union 112 11), (70, .union 112 14), (49, .union 112 15),
  (34, .union 112 46), (123, .union 113 44), (72, .union 114 45), (23, .union 114 78), (2, .union 115 13),
  (160, .union 291 268), (4, .union 300 269), (34, .union 300 270), (110, .union 323 268), (135, .union 352 268),
  (87, .union 353 268), (87, .union 354 268), (8, .union 355 268), (160, .union 368 268), (96, .union 369 268),
  (96, .union 370 268), (23, .union 523 268), (27, .union 525 270), (61, .union 526 269), (5, .union 526 300),
  (16, .union 527 268), (189, .union 547 268), (47, .union 556 268), (4, .union 556 270), (20, .union 556 525),
  (9, .union 557 268), (139, .union 579 268), (23, .union 588 268), (158, .union 608 268), (117, .union 609 268),
  (117, .union 610 268), (44, .union 611 268), (189, .union 624 268), (132, .union 625 268), (132, .union 626 268),
  (66, .union 771 113), (22, .union 771 115), (9, .union 771 268), (41, .union 771 627), (160, .union 801 268),
  (160, .union 802 268), (96, .union 803 268), (104, .union 833 35), (110, .union 834 524), (87, .union 1059 864),
  (129, .union 1091 268), (2, .union 1100 1059), (20, .union 1120 835), (14, .union 1120 880), (111, .union 1120 1036),
  (4, .union 1120 1039), (4, .union 1121 835), (62, .union 1121 1068), (82, .union 1122 1037), (8, .union 1122 1121),
  (40, .union 1123 268), (45, .union 1136 771), (36, .union 1136 780), (85, .union 1136 1038), (11, .union 1137 835),
  (31, .union 1137 880), (22, .union 1137 1036), (6, .union 1138 780), (6, .union 1138 833), (50, .union 1138 880),
  (13, .union 1138 1035), (3, .union 1138 1037), (19, .union 1283 98), (151, .union 1283 268), (2, .union 1283 627),
  (14, .union 1292 1136), (41, .union 1292 1137), (150, .union 1313 268), (150, .union 1314 268), (100, .union 1345 115),
  (100, .union 1346 268), (24, .union 1376 780), (45, .union 1376 1059), (5, .union 1376 1121), (5, .union 1376 1122),
  (45, .union 1392 1059), (10, .union 1392 1100), (14, .union 1392 1137), (14, .union 1392 1138), (171, .union 1539 268),
  (31, .union 1539 524), (13, .union 1545 1122), (13, .union 1546 525), (85, .union 1548 268), (4, .union 1549 526),
  (4, .union 1550 525), (179, .union 1569 268), (179, .union 1570 268), (120, .union 1571 268), (129, .union 1601 268),
  (129, .union 1602 268), (59, .union 1603 268), (107, .union 1632 268), (31, .union 1633 268), (31, .union 1634 268),
  (120, .union 1648 268), (28, .union 1649 1138), (28, .union 1650 1121), (86, .union 1792 67), (21, .union 1792 97),
  (94, .union 1792 114), (14, .union 1793 35), (151, .union 1793 268), (7, .union 1793 526), (8, .union 1794 115),
  (151, .union 1794 268), (13, .union 1794 525), (111, .union 1795 268), (30, .union 1804 1315), (23, .union 1804 1347),
  (150, .union 1824 268), (84, .union 1825 268), (84, .union 1826 268), (100, .union 1856 268), (23, .union 1857 268),
  (23, .union 1858 268), (11, .union 1920 35), (78, .union 1920 67), (54, .union 1920 99), (100, .union 1920 268),
  (182, .union 1921 268), (17, .union 1921 526), (182, .union 1922 268), (17, .union 1922 525), (122, .union 1923 268),
  (54, .union 1932 1315), (172, .union 1952 268), (90, .union 1953 268), (90, .union 1954 268), (111, .union 1984 268),
  (18, .union 1985 268), (18, .union 1986 268), (1100, .known 2047), (832, .known 2046), (832, .known 2045),
  (1000, .known 2043), (1000, .known 2031), (1000, .known 1919), (191, .fixed 289 false), (191, .fixed 290 false),
  (153, .fixed 321 false), (153, .fixed 322 false), (214, .fixed 545 false), (214, .fixed 546 false), (176, .fixed 577 false),
  (176, .fixed 578 false), (206, .fixed 1057 false), (206, .fixed 1058 false), (168, .fixed 1089 false), (168, .fixed 1090 false),
  (62, .fixed 265 false), (62, .fixed 266 false), (85, .fixed 521 false), (85, .fixed 522 false), (77, .fixed 1033 false),
  (77, .fixed 1034 false), (44, .fixed 296 false), (6, .fixed 328 false), (67, .fixed 552 false), (29, .fixed 584 false),
  (59, .fixed 1064 false), (21, .fixed 1096 false), (209, .fixed 769 false), (209, .fixed 770 false), (201, .fixed 1281 false),
  (201, .fixed 1282 false), (224, .fixed 1537 false), (224, .fixed 1538 false), (191, .fixed 800 false), (153, .fixed 832 false),
  (184, .fixed 1312 false), (145, .fixed 1344 false), (206, .fixed 1568 false), (168, .fixed 1600 false), (67, .fixed 41 false),
  (67, .fixed 42 false), (29, .fixed 73 false), (29, .fixed 74 false), (209, .fixed 259 false), (232, .fixed 515 false),
  (224, .fixed 1027 false), (62, .fixed 776 false), (54, .fixed 1288 false), (77, .fixed 1544 false), (6600, .fixed 268 true)]

def fiveTree41Node10 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix10 :=
  .leaf fiveTree41Combo10 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix10
    fiveTree41Combo10 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node10

end UnionClosedBoundary.FiniteMask
