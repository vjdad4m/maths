import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo14 : ShapeLPCombo 11 := [
  (5, .score 0), (5, .score 1), (20, .score 3), (20, .score 5), (14, .score 6),
  (14, .score 8), (11, .score 9), (10, .score 10), (58, .union 67 41), (43, .union 75 43),
  (118, .union 76 35), (43, .union 76 42), (15, .union 77 41), (9, .union 78 46), (26, .union 97 13),
  (39, .union 97 73), (39, .union 98 42), (31, .union 99 15), (18, .union 104 13), (2, .union 108 74),
  (32, .union 112 14), (50, .union 112 73), (59, .union 112 74), (139, .union 113 11), (46, .union 114 15),
  (34, .union 114 45), (43, .union 114 78), (43, .union 115 13), (57, .union 115 15), (9, .union 120 41),
  (103, .union 259 44), (34, .union 259 73), (14, .union 259 74), (54, .union 259 99), (7, .union 259 108),
  (16, .union 259 112), (39, .union 291 269), (42, .union 323 270), (24, .union 332 267), (59, .union 352 268),
  (13, .union 354 267), (24, .union 515 268), (14, .union 515 300), (62, .union 515 368), (5, .union 515 370),
  (13, .union 523 353), (106, .union 525 323), (32, .union 525 332), (11, .union 526 332), (56, .union 527 291),
  (88, .union 547 269), (31, .union 547 526), (17, .union 556 527), (21, .union 585 269), (22, .union 585 526),
  (25, .union 586 267), (18, .union 586 515), (8, .union 588 515), (83, .union 588 526), (78, .union 608 524),
  (38, .union 609 267), (38, .union 610 527), (37, .union 624 515), (35, .union 626 523), (12, .union 771 11),
  (57, .union 771 45), (82, .union 771 46), (105, .union 800 79), (18, .union 800 329), (18, .union 800 330),
  (5, .union 800 369), (22, .union 800 556), (172, .union 800 579), (41, .union 800 589), (124, .union 800 590),
  (86, .union 800 776), (47, .union 800 777), (47, .union 800 778), (96, .union 800 780), (47, .union 800 781),
  (47, .union 800 782), (43, .union 801 268), (43, .union 802 15), (9, .union 832 13), (114, .union 832 14),
  (95, .union 833 800), (95, .union 834 800), (46, .union 835 800), (17, .union 1027 44), (9, .union 1027 77),
  (53, .union 1027 97), (16, .union 1027 114), (2, .union 1027 271), (155, .union 1027 800), (139, .union 1035 800),
  (195, .union 1036 800), (188, .union 1037 800), (188, .union 1038 800), (159, .union 1039 800), (53, .union 1068 800),
  (187, .union 1091 800), (106, .union 1100 800), (90, .union 1120 800), (53, .union 1121 800), (53, .union 1122 800),
  (47, .union 1123 800), (101, .union 1136 800), (53, .union 1137 800), (53, .union 1138 800), (120, .union 1283 77),
  (66, .union 1283 98), (6, .union 1283 99), (97, .union 1288 800), (62, .union 1289 800), (62, .union 1290 800),
  (26, .union 1292 771), (78, .union 1292 1059), (65, .union 1293 800), (65, .union 1294 800), (28, .union 1312 527),
  (57, .union 1313 800), (57, .union 1314 800), (65, .union 1344 35), (13, .union 1344 98), (35, .union 1344 625),
  (12, .union 1344 800), (110, .union 1345 800), (110, .union 1346 800), (102, .union 1392 800), (49, .union 1539 624),
  (57, .union 1539 1097), (57, .union 1539 1098), (7, .union 1539 1292), (46, .union 1539 1347), (116, .union 1544 800),
  (66, .union 1545 1312), (87, .union 1546 800), (36, .union 1547 800), (41, .union 1548 47), (27, .union 1548 74),
  (25, .union 1548 800), (95, .union 1549 800), (95, .union 1550 800), (43, .union 1568 67), (70, .union 1568 524),
  (15, .union 1569 268), (46, .union 1569 523), (21, .union 1569 1545), (55, .union 1570 270), (27, .union 1570 271),
  (30, .union 1571 523), (85, .union 1600 13), (63, .union 1600 800), (5, .union 1600 1027), (24, .union 1601 515),
  (111, .union 1601 800), (24, .union 1602 67), (111, .union 1602 800), (168, .union 1603 800), (5, .union 1608 800),
  (35, .union 1792 11), (43, .union 1792 13), (78, .union 1792 14), (45, .union 1793 15), (53, .union 1793 75),
  (35, .union 1793 525), (7, .union 1793 800), (92, .union 1794 78), (47, .union 1794 800), (52, .union 1795 270),
  (48, .union 1795 271), (10, .union 1800 800), (1, .union 1804 515), (5, .union 1824 15), (34, .union 1826 271),
  (5, .union 1826 1065), (1, .union 1826 1347), (24, .union 1856 268), (33, .union 1856 515), (99, .union 1920 67),
  (20, .union 1920 74), (8, .union 1920 524), (3, .union 1920 527), (57, .union 1920 1059), (150, .union 1921 800),
  (9, .union 1921 1344), (116, .union 1922 800), (43, .union 1922 1548), (109, .union 1923 800), (1, .union 1928 800),
  (21, .union 1953 515), (27, .union 1953 524), (17, .union 1953 1347), (27, .union 1954 526), (5, .union 1954 1066),
  (59, .union 1984 800), (1100, .known 2047), (887, .known 2046), (887, .known 2045), (1000, .known 2043),
  (1000, .known 2031), (1000, .known 1919), (123, .fixed 289 false), (123, .fixed 290 false), (164, .fixed 321 false),
  (164, .fixed 322 false), (142, .fixed 545 false), (142, .fixed 546 false), (183, .fixed 577 false), (183, .fixed 578 false),
  (153, .fixed 1057 false), (153, .fixed 1058 false), (194, .fixed 1089 false), (194, .fixed 1090 false), (126, .fixed 265 false),
  (126, .fixed 266 false), (146, .fixed 521 false), (146, .fixed 522 false), (157, .fixed 1033 false), (157, .fixed 1034 false),
  (22, .fixed 296 false), (63, .fixed 328 false), (41, .fixed 552 false), (82, .fixed 584 false), (52, .fixed 1064 false),
  (93, .fixed 1096 false), (186, .fixed 769 false), (186, .fixed 770 false), (198, .fixed 1281 false), (198, .fixed 1282 false),
  (217, .fixed 1537 false), (217, .fixed 1538 false), (5057, .fixed 800 true)]

def fiveTree41Node14 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix14 :=
  .leaf fiveTree41Combo14 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix14
    fiveTree41Combo14 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node14

end UnionClosedBoundary.FiniteMask
