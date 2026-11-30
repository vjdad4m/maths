import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo11 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (29, .score 3), (13, .score 5), (13, .score 6),
  (14, .score 8), (11, .score 9), (6, .score 10), (28, .union 76 35), (62, .union 78 35),
  (84, .union 97 11), (78, .union 97 76), (3, .union 97 77), (84, .union 98 13), (82, .union 98 14),
  (20, .union 99 11), (21, .union 99 14), (14, .union 104 67), (68, .union 112 13), (21, .union 112 14),
  (120, .union 112 15), (37, .union 113 45), (85, .union 114 44), (28, .union 114 77), (23, .union 115 44),
  (62, .union 115 46), (4, .union 120 67), (30, .union 352 323), (70, .union 353 291), (25, .union 354 291),
  (11, .union 370 369), (18, .union 524 352), (52, .union 547 270), (97, .union 547 323), (27, .union 579 352),
  (131, .union 579 368), (1, .union 579 369), (16, .union 588 525), (11, .union 588 547), (100, .union 608 268),
  (39, .union 608 524), (37, .union 609 352), (65, .union 609 526), (27, .union 610 291), (45, .union 610 354),
  (30, .union 610 525), (38, .union 611 525), (52, .union 624 269), (62, .union 624 369), (23, .union 624 523),
  (11, .union 624 526), (17, .union 624 527), (1, .union 625 370), (68, .union 625 524), (62, .union 626 370),
  (9, .union 626 526), (27, .union 626 556), (8, .union 771 14), (123, .union 776 355), (142, .union 776 771),
  (92, .union 801 776), (92, .union 802 776), (26, .union 803 776), (92, .union 833 776), (92, .union 834 776),
  (26, .union 835 776), (35, .union 864 776), (31, .union 880 776), (65, .union 1035 776), (158, .union 1036 776),
  (127, .union 1037 776), (127, .union 1038 776), (69, .union 1039 776), (202, .union 1059 776), (70, .union 1068 776),
  (202, .union 1091 776), (70, .union 1100 776), (172, .union 1120 776), (145, .union 1121 776), (145, .union 1122 776),
  (90, .union 1123 776), (207, .union 1136 776), (166, .union 1137 776), (166, .union 1138 776), (46, .union 1283 99),
  (56, .union 1283 113), (55, .union 1283 114), (36, .union 1283 627), (58, .union 1288 776), (48, .union 1292 776),
  (135, .union 1313 776), (135, .union 1314 776), (135, .union 1345 776), (135, .union 1346 776), (77, .union 1376 776),
  (83, .union 1392 776), (189, .union 1539 776), (17, .union 1539 780), (10, .union 1544 625), (8, .union 1544 1065),
  (8, .union 1544 1066), (57, .union 1544 1315), (12, .union 1545 1292), (19, .union 1545 1539), (30, .union 1546 77),
  (24, .union 1548 45), (62, .union 1548 67), (1, .union 1548 76), (4, .union 1548 108), (26, .union 1549 776),
  (26, .union 1550 776), (167, .union 1569 776), (167, .union 1570 776), (118, .union 1571 776), (167, .union 1601 776),
  (167, .union 1602 776), (118, .union 1603 776), (110, .union 1632 776), (47, .union 1633 776), (47, .union 1634 776),
  (123, .union 1648 776), (47, .union 1649 776), (47, .union 1650 776), (48, .union 1792 35), (57, .union 1792 67),
  (6, .union 1792 112), (72, .union 1792 115), (20, .union 1793 14), (5, .union 1793 114), (132, .union 1793 776),
  (26, .union 1794 114), (132, .union 1794 776), (17, .union 1795 99), (89, .union 1795 113), (21, .union 1800 1315),
  (6, .union 1804 291), (35, .union 1804 625), (16, .union 1804 626), (8, .union 1804 1097), (8, .union 1804 1098),
  (78, .union 1804 1347), (100, .union 1824 776), (35, .union 1825 776), (35, .union 1826 776), (100, .union 1856 776),
  (35, .union 1857 776), (35, .union 1858 776), (57, .union 1920 35), (73, .union 1920 67), (33, .union 1920 99),
  (56, .union 1920 776), (16, .union 1921 35), (165, .union 1921 776), (16, .union 1922 113), (165, .union 1922 776),
  (116, .union 1923 776), (111, .union 1952 776), (33, .union 1953 776), (33, .union 1954 776), (111, .union 1984 776),
  (33, .union 1985 776), (33, .union 1986 776), (1100, .known 2047), (856, .known 2046), (856, .known 2045),
  (1000, .known 2043), (1000, .known 2031), (1000, .known 1919), (158, .fixed 289 false), (158, .fixed 290 false),
  (158, .fixed 321 false), (158, .fixed 322 false), (183, .fixed 545 false), (183, .fixed 546 false), (183, .fixed 577 false),
  (183, .fixed 578 false), (217, .fixed 1057 false), (217, .fixed 1058 false), (217, .fixed 1089 false), (217, .fixed 1090 false),
  (52, .fixed 265 false), (52, .fixed 266 false), (77, .fixed 521 false), (77, .fixed 522 false), (110, .fixed 1033 false),
  (110, .fixed 1034 false), (7, .fixed 296 false), (7, .fixed 328 false), (32, .fixed 552 false), (32, .fixed 584 false),
  (65, .fixed 1064 false), (65, .fixed 1096 false), (176, .fixed 769 false), (176, .fixed 770 false), (209, .fixed 1281 false),
  (209, .fixed 1282 false), (234, .fixed 1537 false), (234, .fixed 1538 false), (131, .fixed 800 false), (131, .fixed 832 false),
  (164, .fixed 1312 false), (164, .fixed 1344 false), (190, .fixed 1568 false), (190, .fixed 1600 false), (59, .fixed 41 false),
  (59, .fixed 42 false), (59, .fixed 73 false), (59, .fixed 74 false), (203, .fixed 259 false), (228, .fixed 515 false),
  (262, .fixed 1027 false), (6745, .fixed 776 true)]

def fiveTree41Node11 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix11 :=
  .leaf fiveTree41Combo11 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix11
    fiveTree41Combo11 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node11

end UnionClosedBoundary.FiniteMask
