import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo15 : ShapeLPCombo 11 := [
  (14, .score 0), (4, .score 1), (17, .score 3), (13, .score 5), (12, .score 6),
  (17, .score 8), (14, .score 9), (9, .score 10), (50, .union 97 14), (6, .union 112 13),
  (85, .union 113 15), (16, .union 113 45), (3, .union 114 15), (45, .union 259 44), (43, .union 259 76),
  (69, .union 259 112), (75, .union 291 270), (68, .union 323 270), (46, .union 354 268), (23, .union 515 43),
  (78, .union 515 76), (20, .union 515 99), (4, .union 525 354), (52, .union 547 525), (9, .union 579 524),
  (5, .union 588 515), (31, .union 588 525), (23, .union 588 547), (73, .union 608 268), (40, .union 610 269),
  (32, .union 624 515), (71, .union 769 11), (31, .union 769 13), (92, .union 769 35), (94, .union 769 41),
  (165, .union 769 42), (51, .union 769 43), (119, .union 769 44), (91, .union 769 45), (198, .union 769 46),
  (80, .union 769 47), (108, .union 769 67), (100, .union 769 73), (170, .union 769 74), (81, .union 769 75),
  (74, .union 769 76), (114, .union 769 77), (205, .union 769 78), (88, .union 769 79), (203, .union 769 98),
  (54, .union 769 99), (107, .union 769 104), (91, .union 769 106), (124, .union 769 108), (100, .union 769 110),
  (153, .union 769 112), (165, .union 769 114), (139, .union 769 115), (124, .union 769 120), (100, .union 769 122),
  (140, .union 769 124), (43, .union 769 298), (10, .union 769 330), (82, .union 769 332), (107, .union 769 352),
  (58, .union 769 523), (148, .union 769 526), (15, .union 769 527), (68, .union 769 554), (70, .union 769 556),
  (72, .union 769 558), (55, .union 769 586), (80, .union 769 590), (54, .union 769 608), (9, .union 769 609),
  (57, .union 769 624), (78, .union 770 114), (46, .union 770 300), (31, .union 771 556), (59, .union 780 769),
  (21, .union 802 524), (4, .union 802 525), (7, .union 1027 354), (56, .union 1027 524), (131, .union 1027 626),
  (106, .union 1035 769), (215, .union 1036 769), (65, .union 1037 800), (74, .union 1037 834), (230, .union 1038 769),
  (102, .union 1039 769), (1, .union 1039 834), (148, .union 1059 769), (116, .union 1066 769), (149, .union 1068 769),
  (131, .union 1070 769), (155, .union 1091 769), (32, .union 1097 769), (123, .union 1098 769), (155, .union 1100 769),
  (139, .union 1102 769), (18, .union 1120 515), (146, .union 1120 769), (74, .union 1121 769), (165, .union 1122 769),
  (39, .union 1123 769), (197, .union 1136 769), (79, .union 1137 769), (190, .union 1138 769), (93, .union 1281 14),
  (26, .union 1281 44), (82, .union 1282 97), (49, .union 1282 99), (33, .union 1282 267), (26, .union 1282 778),
  (29, .union 1283 300), (65, .union 1283 368), (76, .union 1288 769), (75, .union 1290 769), (19, .union 1292 769),
  (43, .union 1294 802), (37, .union 1294 835), (28, .union 1312 770), (95, .union 1312 832), (4, .union 1312 1039),
  (25, .union 1313 11), (40, .union 1314 11), (25, .union 1314 269), (9, .union 1314 624), (20, .union 1314 625),
  (20, .union 1314 1027), (1, .union 1314 1039), (96, .union 1344 13), (24, .union 1344 800), (12, .union 1344 1283),
  (21, .union 1345 782), (101, .union 1346 15), (13, .union 1346 803), (42, .union 1376 769), (40, .union 1392 769),
  (39, .union 1537 330), (100, .union 1537 370), (20, .union 1538 586), (32, .union 1538 588), (16, .union 1538 609),
  (25, .union 1538 1065), (18, .union 1538 1288), (88, .union 1538 1292), (29, .union 1539 368), (5, .union 1539 588),
  (7, .union 1539 610), (50, .union 1539 624), (40, .union 1539 769), (114, .union 1544 769), (9, .union 1545 1538),
  (100, .union 1546 769), (24, .union 1548 67), (98, .union 1548 579), (11, .union 1548 1345), (82, .union 1550 35),
  (29, .union 1550 368), (7, .union 1568 524), (139, .union 1568 769), (51, .union 1569 610), (42, .union 1570 67),
  (27, .union 1570 524), (73, .union 1570 769), (11, .union 1571 1039), (19, .union 1576 769), (19, .union 1580 769),
  (21, .union 1600 11), (131, .union 1600 769), (57, .union 1601 524), (50, .union 1602 13), (16, .union 1602 35),
  (26, .union 1602 354), (37, .union 1602 769), (19, .union 1603 769), (25, .union 1608 769), (20, .union 1612 769),
  (67, .union 1632 769), (190, .union 1634 769), (71, .union 1648 769), (28, .union 1650 771), (39, .union 1792 268),
  (14, .union 1792 270), (19, .union 1792 610), (23, .union 1792 776), (20, .union 1792 1602), (9, .union 1793 354),
  (55, .union 1794 113), (11, .union 1794 588), (34, .union 1794 776), (19, .union 1824 526), (25, .union 1856 547),
  (110, .union 1920 14), (13, .union 1920 323), (9, .union 1920 1346), (21, .union 1922 67), (29, .union 1922 271),
  (16, .union 1922 526), (45, .union 1922 527), (12, .union 1952 769), (20, .union 1984 769), (1100, .known 2047),
  (712, .known 2046), (924, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1919),
  (94, .fixed 289 false), (165, .fixed 290 false), (100, .fixed 321 false), (170, .fixed 322 false), (114, .fixed 545 false),
  (185, .fixed 546 false), (119, .fixed 577 false), (190, .fixed 578 false), (152, .fixed 1057 false), (222, .fixed 1058 false),
  (157, .fixed 1089 false), (228, .fixed 1090 false), (62, .fixed 265 false), (133, .fixed 266 false), (82, .fixed 521 false),
  (153, .fixed 522 false), (119, .fixed 1033 false), (190, .fixed 1034 false), (70, .fixed 296 false), (75, .fixed 328 false),
  (89, .fixed 552 false), (95, .fixed 584 false), (127, .fixed 1064 false), (132, .fixed 1096 false), (8377, .fixed 769 true)]

def fiveTree41Node15 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix15 :=
  .leaf fiveTree41Combo15 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix15
    fiveTree41Combo15 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node15

end UnionClosedBoundary.FiniteMask
