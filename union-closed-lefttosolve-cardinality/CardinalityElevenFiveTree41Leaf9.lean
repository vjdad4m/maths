import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo9 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (22, .score 3), (13, .score 5), (13, .score 6),
  (11, .score 8), (11, .score 9), (11, .score 10), (156, .union 76 35), (59, .union 97 11),
  (33, .union 97 44), (49, .union 98 11), (20, .union 98 13), (33, .union 98 14), (9, .union 98 43),
  (9, .union 98 75), (18, .union 104 97), (18, .union 104 98), (48, .union 112 13), (48, .union 112 14),
  (46, .union 113 15), (30, .union 115 14), (1, .union 120 98), (70, .union 120 115), (75, .union 124 67),
  (11, .union 332 270), (78, .union 332 323), (49, .union 353 269), (32, .union 370 369), (54, .union 526 354),
  (76, .union 556 368), (9, .union 579 291), (55, .union 579 352), (13, .union 579 556), (11, .union 588 525),
  (11, .union 588 526), (66, .union 588 547), (27, .union 608 267), (89, .union 608 300), (28, .union 608 354),
  (82, .union 609 270), (82, .union 610 525), (27, .union 624 523), (51, .union 624 526), (45, .union 625 368),
  (22, .union 625 527), (45, .union 626 370), (32, .union 626 579), (49, .union 771 368), (58, .union 801 44),
  (31, .union 801 97), (12, .union 801 626), (3, .union 803 114), (27, .union 1035 780), (18, .union 1037 777),
  (11, .union 1037 782), (35, .union 1037 864), (87, .union 1059 833), (6, .union 1091 269), (21, .union 1091 625),
  (15, .union 1091 1068), (26, .union 1100 864), (100, .union 1120 834), (3, .union 1120 835), (3, .union 1121 780),
  (19, .union 1122 1059), (62, .union 1122 1100), (18, .union 1136 778), (100, .union 1136 802), (13, .union 1136 833),
  (21, .union 1136 1038), (11, .union 1137 864), (78, .union 1137 880), (55, .union 1138 1068), (32, .union 1138 1121),
  (1, .union 1283 14), (44, .union 1283 44), (7, .union 1289 1038), (8, .union 1290 1068), (10, .union 1290 1120),
  (22, .union 1292 1039), (82, .union 1292 1283), (11, .union 1293 1068), (11, .union 1294 1289), (98, .union 1313 45),
  (2, .union 1313 1292), (10, .union 1314 97), (12, .union 1314 370), (21, .union 1345 44), (79, .union 1345 1314),
  (23, .union 1346 525), (31, .union 1346 1120), (46, .union 1346 1121), (34, .union 1376 780), (78, .union 1392 771),
  (89, .union 1539 352), (38, .union 1539 1376), (18, .union 1545 1136), (18, .union 1546 269), (43, .union 1548 547),
  (64, .union 1548 624), (11, .union 1549 269), (11, .union 1550 323), (46, .union 1569 78), (45, .union 1569 112),
  (8, .union 1569 114), (79, .union 1570 15), (21, .union 1570 114), (3, .union 1571 323), (98, .union 1601 46),
  (2, .union 1601 1059), (21, .union 1602 108), (22, .union 1602 112), (57, .union 1602 369), (3, .union 1603 1315),
  (1, .union 1632 13), (6, .union 1632 104), (23, .union 1632 270), (42, .union 1632 780), (2, .union 1632 1138),
  (51, .union 1648 78), (27, .union 1648 353), (108, .union 1792 13), (64, .union 1792 14), (29, .union 1793 77),
  (22, .union 1793 271), (67, .union 1793 1091), (50, .union 1794 108), (31, .union 1794 269), (11, .union 1794 781),
  (26, .union 1794 1037), (25, .union 1795 1037), (6, .union 1800 353), (3, .union 1800 1347), (17, .union 1824 67),
  (68, .union 1824 77), (6, .union 1824 112), (80, .union 1856 67), (11, .union 1856 99), (11, .union 1920 98),
  (80, .union 1920 99), (28, .union 1920 624), (87, .union 1920 1038), (133, .union 1921 113), (16, .union 1922 35),
  (100, .union 1922 291), (18, .union 1922 323), (20, .union 1923 112), (24, .union 1952 104), (29, .union 1952 112),
  (47, .union 1952 114), (100, .union 1984 114), (1100, .known 2047), (793, .known 2046), (793, .known 2045),
  (1000, .known 2043), (1000, .known 2031), (1000, .known 1919), (165, .fixed 289 false), (165, .fixed 290 false),
  (165, .fixed 321 false), (165, .fixed 322 false), (165, .fixed 545 false), (165, .fixed 546 false), (165, .fixed 577 false),
  (165, .fixed 578 false), (165, .fixed 1057 false), (165, .fixed 1058 false), (165, .fixed 1089 false), (165, .fixed 1090 false),
  (101, .fixed 265 false), (101, .fixed 266 false), (101, .fixed 521 false), (101, .fixed 522 false), (101, .fixed 1033 false),
  (101, .fixed 1034 false), (80, .fixed 296 false), (80, .fixed 328 false), (80, .fixed 552 false), (80, .fixed 584 false),
  (80, .fixed 1064 false), (80, .fixed 1096 false), (179, .fixed 769 false), (179, .fixed 770 false), (179, .fixed 1281 false),
  (179, .fixed 1282 false), (179, .fixed 1537 false), (179, .fixed 1538 false), (158, .fixed 800 false), (158, .fixed 832 false),
  (158, .fixed 1312 false), (158, .fixed 1344 false), (158, .fixed 1568 false), (158, .fixed 1600 false), (87, .fixed 41 false),
  (87, .fixed 42 false), (87, .fixed 73 false), (87, .fixed 74 false), (186, .fixed 259 false), (186, .fixed 515 false),
  (186, .fixed 1027 false), (94, .fixed 776 false), (94, .fixed 1288 false), (94, .fixed 1544 false), (170, .fixed 268 false),
  (170, .fixed 524 false), (170, .fixed 1036 false)]

def fiveTree41Node9 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix9 :=
  .leaf fiveTree41Combo9 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix9
    fiveTree41Combo9 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node9

end UnionClosedBoundary.FiniteMask
