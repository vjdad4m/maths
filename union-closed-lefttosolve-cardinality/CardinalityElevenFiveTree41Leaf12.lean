import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo12 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (21, .score 3), (12, .score 5), (12, .score 6),
  (12, .score 8), (10, .score 9), (10, .score 10), (38, .union 76 35), (25, .union 78 45),
  (22, .union 97 13), (67, .union 97 14), (20, .union 98 14), (48, .union 99 13), (35, .union 112 13),
  (32, .union 112 14), (55, .union 113 14), (95, .union 113 15), (62, .union 114 45), (1, .union 259 43),
  (166, .union 259 44), (12, .union 259 45), (1, .union 259 75), (128, .union 259 76), (50, .union 259 77),
  (64, .union 259 97), (136, .union 259 98), (82, .union 259 104), (92, .union 259 108), (57, .union 259 115),
  (92, .union 259 120), (101, .union 259 124), (23, .union 332 269), (20, .union 332 270), (32, .union 352 268),
  (24, .union 354 269), (63, .union 368 270), (119, .union 515 268), (16, .union 515 352), (38, .union 515 370),
  (17, .union 523 270), (67, .union 525 291), (15, .union 526 354), (8, .union 547 300), (13, .union 547 332),
  (80, .union 547 369), (10, .union 554 268), (1, .union 558 259), (101, .union 579 556), (2, .union 585 525),
  (74, .union 588 353), (12, .union 588 526), (12, .union 590 259), (105, .union 608 355), (44, .union 608 370),
  (11, .union 608 524), (92, .union 609 526), (52, .union 610 269), (5, .union 624 268), (41, .union 624 525),
  (22, .union 624 588), (9, .union 625 291), (59, .union 625 524), (9, .union 626 291), (10, .union 626 527),
  (6, .union 771 585), (91, .union 801 114), (7, .union 802 556), (1, .union 1027 113), (109, .union 1027 524),
  (34, .union 1036 355), (48, .union 1036 864), (86, .union 1037 802), (74, .union 1038 834), (9, .union 1039 780),
  (35, .union 1059 864), (68, .union 1091 35), (32, .union 1091 114), (9, .union 1098 355), (42, .union 1100 780),
  (65, .union 1100 1059), (95, .union 1120 776), (43, .union 1120 1027), (23, .union 1120 1037), (47, .union 1121 780),
  (43, .union 1121 1038), (2, .union 1122 771), (91, .union 1122 833), (91, .union 1123 259), (93, .union 1136 771),
  (19, .union 1136 834), (23, .union 1136 880), (22, .union 1137 1036), (103, .union 1138 1068), (49, .union 1283 77),
  (42, .union 1283 368), (9, .union 1283 780), (17, .union 1288 1035), (78, .union 1288 1137), (68, .union 1292 880),
  (90, .union 1313 67), (13, .union 1314 15), (9, .union 1314 67), (2, .union 1314 112), (8, .union 1314 113),
  (38, .union 1314 624), (21, .union 1314 1027), (85, .union 1345 624), (5, .union 1345 1068), (8, .union 1346 553),
  (85, .union 1346 626), (9, .union 1392 778), (75, .union 1392 1036), (6, .union 1392 1289), (34, .union 1539 332),
  (83, .union 1539 1376), (99, .union 1544 352), (1, .union 1544 1065), (8, .union 1544 1290), (24, .union 1545 1136),
  (26, .union 1546 259), (124, .union 1548 259), (11, .union 1549 354), (7, .union 1549 1097), (20, .union 1550 259),
  (108, .union 1569 259), (16, .union 1570 67), (20, .union 1570 112), (35, .union 1570 115), (39, .union 1570 1292),
  (10, .union 1576 354), (6, .union 1576 525), (8, .union 1580 259), (23, .union 1601 112), (57, .union 1601 259),
  (17, .union 1601 354), (110, .union 1602 259), (10, .union 1608 586), (6, .union 1608 1037), (8, .union 1612 259),
  (100, .union 1632 259), (111, .union 1648 259), (96, .union 1792 11), (42, .union 1792 13), (12, .union 1792 112),
  (11, .union 1792 355), (11, .union 1792 1601), (107, .union 1793 112), (69, .union 1794 368), (33, .union 1794 625),
  (7, .union 1794 777), (15, .union 1800 610), (6, .union 1804 1065), (1, .union 1804 1066), (41, .union 1824 67),
  (59, .union 1824 259), (76, .union 1856 78), (23, .union 1856 113), (25, .union 1920 13), (55, .union 1920 35),
  (101, .union 1920 46), (27, .union 1920 610), (37, .union 1921 99), (82, .union 1921 300), (5, .union 1922 67),
  (84, .union 1922 323), (33, .union 1922 1136), (8, .union 1928 1066), (110, .union 1952 259), (110, .union 1984 259),
  (1100, .known 2047), (765, .known 2046), (770, .known 2045), (1000, .known 2043), (1000, .known 2031),
  (1000, .known 1919), (153, .fixed 289 false), (155, .fixed 290 false), (153, .fixed 321 false), (155, .fixed 322 false),
  (166, .fixed 545 false), (168, .fixed 546 false), (166, .fixed 577 false), (168, .fixed 578 false), (166, .fixed 1057 false),
  (168, .fixed 1058 false), (166, .fixed 1089 false), (168, .fixed 1090 false), (88, .fixed 265 false), (89, .fixed 266 false),
  (101, .fixed 521 false), (103, .fixed 522 false), (101, .fixed 1033 false), (102, .fixed 1034 false), (82, .fixed 296 false),
  (82, .fixed 328 false), (95, .fixed 552 false), (95, .fixed 584 false), (95, .fixed 1064 false), (95, .fixed 1096 false),
  (166, .fixed 769 false), (168, .fixed 770 false), (165, .fixed 1281 false), (167, .fixed 1282 false), (179, .fixed 1537 false),
  (181, .fixed 1538 false), (160, .fixed 800 false), (160, .fixed 832 false), (160, .fixed 1312 false), (160, .fixed 1344 false),
  (173, .fixed 1568 false), (173, .fixed 1600 false), (88, .fixed 41 false), (90, .fixed 42 false), (88, .fixed 73 false),
  (90, .fixed 74 false), (1876, .fixed 259 true)]

def fiveTree41Node12 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix12 :=
  .leaf fiveTree41Combo12 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix12
    fiveTree41Combo12 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node12

end UnionClosedBoundary.FiniteMask
