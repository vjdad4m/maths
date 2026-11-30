import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo13 : ShapeLPCombo 11 := [
  (9, .score 0), (7, .score 1), (28, .score 3), (18, .score 5), (12, .score 6),
  (9, .score 8), (8, .score 9), (8, .score 10), (206, .union 67 41), (38, .union 76 35),
  (80, .union 76 41), (5, .union 76 42), (60, .union 77 41), (85, .union 78 41), (17, .union 97 14),
  (106, .union 97 41), (44, .union 98 13), (98, .union 98 14), (35, .union 99 13), (7, .union 99 41),
  (42, .union 99 44), (140, .union 112 41), (26, .union 112 42), (22, .union 112 74), (13, .union 113 13),
  (106, .union 113 15), (25, .union 113 46), (169, .union 114 41), (92, .union 115 41), (162, .union 124 41),
  (187, .union 259 41), (35, .union 259 44), (60, .union 332 291), (11, .union 354 291), (19, .union 368 323),
  (3, .union 370 369), (93, .union 515 268), (85, .union 515 352), (10, .union 523 368), (39, .union 524 354),
  (13, .union 525 291), (77, .union 525 368), (21, .union 526 369), (27, .union 527 323), (106, .union 547 270),
  (33, .union 579 353), (37, .union 579 368), (72, .union 579 370), (10, .union 579 556), (69, .union 588 323),
  (1, .union 590 41), (47, .union 608 268), (65, .union 608 524), (26, .union 609 353), (43, .union 609 524),
  (81, .union 610 269), (50, .union 624 323), (9, .union 624 370), (95, .union 624 526), (197, .union 771 41),
  (6, .union 782 777), (90, .union 801 41), (115, .union 802 41), (27, .union 803 41), (150, .union 833 41),
  (22, .union 834 267), (175, .union 1027 41), (55, .union 1027 74), (54, .union 1036 880), (107, .union 1059 834),
  (10, .union 1068 880), (175, .union 1091 41), (3, .union 1100 778), (21, .union 1100 782), (46, .union 1100 834),
  (82, .union 1120 776), (24, .union 1121 1038), (94, .union 1122 1036), (53, .union 1136 835), (31, .union 1136 1035),
  (9, .union 1136 1059), (45, .union 1137 864), (64, .union 1138 780), (197, .union 1283 41), (27, .union 1288 1039),
  (49, .union 1288 1120), (6, .union 1288 1136), (6, .union 1289 835), (31, .union 1290 1136), (41, .union 1292 835),
  (90, .union 1313 41), (115, .union 1314 41), (150, .union 1345 41), (40, .union 1346 13), (44, .union 1346 14),
  (91, .union 1346 1037), (38, .union 1376 1038), (29, .union 1392 1038), (6, .union 1539 369), (5, .union 1539 610),
  (103, .union 1539 626), (22, .union 1539 780), (39, .union 1539 1138), (31, .union 1539 1376), (37, .union 1544 352),
  (52, .union 1544 515), (16, .union 1545 1136), (41, .union 1546 41), (100, .union 1548 41), (8, .union 1549 1136),
  (38, .union 1550 41), (100, .union 1569 41), (125, .union 1570 41), (38, .union 1571 1347), (160, .union 1601 41),
  (184, .union 1602 41), (34, .union 1603 354), (50, .union 1603 1292), (27, .union 1603 1294), (78, .union 1632 41),
  (10, .union 1634 778), (1, .union 1634 1347), (84, .union 1648 41), (5, .union 1650 780), (93, .union 1792 11),
  (8, .union 1792 13), (116, .union 1792 41), (181, .union 1793 41), (206, .union 1794 41), (137, .union 1795 41),
  (15, .union 1800 579), (8, .union 1804 370), (36, .union 1824 35), (63, .union 1824 41), (8, .union 1825 610),
  (38, .union 1826 1347), (159, .union 1856 41), (10, .union 1857 1098), (27, .union 1857 1315), (44, .union 1857 1392),
  (73, .union 1858 625), (10, .union 1858 880), (28, .union 1858 1137), (265, .union 1920 41), (1, .union 1921 11),
  (85, .union 1921 35), (48, .union 1921 41), (58, .union 1921 73), (18, .union 1921 778), (240, .union 1922 41),
  (153, .union 1923 41), (8, .union 1928 1347), (111, .union 1952 41), (22, .union 1954 291), (14, .union 1954 1347),
  (183, .union 1984 41), (31, .union 1985 369), (22, .union 1985 523), (9, .union 1985 547), (23, .union 1985 864),
  (16, .union 1986 271), (8, .union 1986 579), (10, .union 1986 586), (18, .union 1986 608), (26, .union 1986 1038),
  (45, .union 1986 1121), (1100, .known 2047), (803, .known 2046), (861, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1919), (140, .fixed 289 false), (159, .fixed 290 false), (186, .fixed 321 false),
  (205, .fixed 322 false), (147, .fixed 545 false), (166, .fixed 546 false), (194, .fixed 577 false), (213, .fixed 578 false),
  (147, .fixed 1057 false), (166, .fixed 1058 false), (194, .fixed 1089 false), (213, .fixed 1090 false), (74, .fixed 265 false),
  (94, .fixed 266 false), (82, .fixed 521 false), (101, .fixed 522 false), (82, .fixed 1033 false), (101, .fixed 1034 false),
  (11, .fixed 296 false), (57, .fixed 328 false), (19, .fixed 552 false), (65, .fixed 584 false), (19, .fixed 1064 false),
  (65, .fixed 1096 false), (210, .fixed 769 false), (230, .fixed 770 false), (210, .fixed 1281 false), (230, .fixed 1282 false),
  (218, .fixed 1537 false), (237, .fixed 1538 false), (147, .fixed 800 false), (193, .fixed 832 false), (147, .fixed 1312 false),
  (193, .fixed 1344 false), (154, .fixed 1568 false), (201, .fixed 1600 false), (5539, .fixed 41 true)]

def fiveTree41Node13 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix13 :=
  .leaf fiveTree41Combo13 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix13
    fiveTree41Combo13 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node13

end UnionClosedBoundary.FiniteMask
