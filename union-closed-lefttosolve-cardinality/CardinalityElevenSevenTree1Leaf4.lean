import CardinalityElevenSevenTree1Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree1Combo4 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (10, .score 4),
  (11, .score 5), (10, .score 6), (15, .score 9), (15, .score 10), (13, .union 54 15),
  (40, .union 58 47), (40, .union 61 58), (26, .union 71 27), (90, .union 75 54), (63, .union 83 53),
  (26, .union 83 60), (10, .union 87 15), (23, .union 89 79), (22, .union 92 83), (51, .union 99 46),
  (42, .union 99 57), (27, .union 99 79), (29, .union 101 83), (19, .union 101 90), (74, .union 101 92),
  (70, .union 102 90), (22, .union 102 92), (39, .union 102 93), (18, .union 105 92), (14, .union 106 71),
  (50, .union 106 91), (10, .union 106 93), (40, .union 107 86), (40, .union 110 87), (58, .union 1539 15),
  (21, .union 1541 15), (37, .union 1541 57), (50, .union 1542 94), (9, .union 1542 101), (58, .union 1545 114),
  (58, .union 1546 53), (37, .union 1548 15), (21, .union 1548 122), (58, .union 1553 89), (58, .union 1554 89),
  (58, .union 1556 23), (40, .union 1560 118), (19, .union 1560 122), (29, .union 1569 45), (22, .union 1569 114),
  (50, .union 1570 31), (10, .union 1572 53), (40, .union 1572 55), (50, .union 1576 75), (21, .union 1584 45),
  (29, .union 1584 58), (58, .union 1601 71), (30, .union 1602 46), (28, .union 1602 120), (58, .union 1604 86),
  (19, .union 1608 54), (40, .union 1608 59), (12, .union 1616 99), (47, .union 1616 105), (50, .union 1632 45),
  (132, .union 1920 39), (107, .union 1920 43), (11, .union 1921 54), (90, .union 1921 108), (70, .union 1921 113),
  (140, .union 1922 30), (30, .union 1922 60), (25, .union 1923 43), (2, .union 1923 57), (35, .union 1923 106),
  (140, .union 1924 77), (30, .union 1924 103), (42, .union 1925 71), (4, .union 1925 92), (9, .union 1925 103),
  (7, .union 1925 116), (41, .union 1926 108), (21, .union 1926 114), (64, .union 1928 27), (66, .union 1928 78),
  (41, .union 1928 86), (62, .union 1929 113), (62, .union 1930 120), (57, .union 1932 85), (5, .union 1932 105),
  (76, .union 1936 60), (74, .union 1936 78), (20, .union 1936 85), (31, .union 1937 114), (31, .union 1937 120),
  (40, .union 1938 62), (22, .union 1938 106), (62, .union 1940 116), (62, .union 1944 85), (81, .union 1952 23),
  (78, .union 1952 29), (1, .union 1952 86), (11, .union 1953 115), (40, .union 1953 117), (50, .union 1954 90),
  (11, .union 1956 120), (40, .union 1956 124), (50, .union 1960 27), (50, .union 1968 57), (32, .union 1984 45),
  (69, .union 1984 51), (40, .union 1984 109), (29, .union 1984 115), (62, .union 1985 51), (62, .union 1986 116),
  (62, .union 1988 29), (22, .union 1992 58), (40, .union 1992 121), (62, .union 2000 105), (50, .union 2016 46),
  (1100, .known 2047), (790, .known 2046), (790, .known 2045), (790, .known 2043), (790, .known 2039),
  (790, .known 2031), (771, .known 2015), (790, .known 1983), (158, .fixed 515 false), (158, .fixed 517 false),
  (158, .fixed 518 false), (158, .fixed 521 false), (158, .fixed 522 false), (158, .fixed 524 false), (158, .fixed 529 false),
  (158, .fixed 530 false), (158, .fixed 532 false), (158, .fixed 536 false), (152, .fixed 545 false), (152, .fixed 546 false),
  (152, .fixed 548 false), (152, .fixed 552 false), (152, .fixed 560 false), (158, .fixed 577 false), (158, .fixed 578 false),
  (158, .fixed 580 false), (158, .fixed 584 false), (158, .fixed 592 false), (152, .fixed 608 false), (158, .fixed 1027 false),
  (158, .fixed 1029 false), (158, .fixed 1030 false), (158, .fixed 1033 false), (158, .fixed 1034 false), (158, .fixed 1036 false),
  (158, .fixed 1041 false), (158, .fixed 1042 false), (158, .fixed 1044 false), (158, .fixed 1048 false), (152, .fixed 1057 false),
  (152, .fixed 1058 false), (152, .fixed 1060 false), (152, .fixed 1064 false), (152, .fixed 1072 false), (158, .fixed 1089 false),
  (158, .fixed 1090 false), (158, .fixed 1092 false), (158, .fixed 1096 false), (158, .fixed 1104 false), (152, .fixed 1120 false),
  (190, .fixed 7 false), (190, .fixed 11 false), (190, .fixed 13 false), (190, .fixed 14 false), (190, .fixed 19 false),
  (190, .fixed 21 false), (190, .fixed 22 false), (190, .fixed 25 false), (190, .fixed 26 false), (190, .fixed 28 false),
  (184, .fixed 35 false), (184, .fixed 37 false), (184, .fixed 38 false), (184, .fixed 41 false), (184, .fixed 42 false),
  (184, .fixed 44 false), (184, .fixed 49 false), (184, .fixed 50 false), (184, .fixed 52 false), (184, .fixed 56 false),
  (190, .fixed 67 false), (190, .fixed 69 false), (190, .fixed 70 false), (190, .fixed 73 false), (190, .fixed 74 false),
  (190, .fixed 76 false), (190, .fixed 81 false), (190, .fixed 82 false), (190, .fixed 84 false), (190, .fixed 88 false),
  (184, .fixed 97 false), (184, .fixed 98 false), (184, .fixed 100 false), (184, .fixed 104 false), (184, .fixed 112 false),
  (127, .fixed 1537 false), (127, .fixed 1538 false), (127, .fixed 1540 false), (127, .fixed 1544 false), (127, .fixed 1552 false),
  (120, .fixed 1568 false), (127, .fixed 1600 false), (99, .fixed 519 false), (99, .fixed 523 false), (99, .fixed 525 false),
  (99, .fixed 526 false), (99, .fixed 531 false), (99, .fixed 533 false), (99, .fixed 534 false), (99, .fixed 537 false),
  (99, .fixed 538 false), (99, .fixed 540 false), (91, .fixed 547 false), (91, .fixed 549 false), (91, .fixed 550 false),
  (91, .fixed 553 false), (91, .fixed 554 false), (91, .fixed 556 false), (91, .fixed 561 false), (91, .fixed 562 false),
  (91, .fixed 564 false), (91, .fixed 568 false), (99, .fixed 579 false), (99, .fixed 581 false), (99, .fixed 582 false),
  (99, .fixed 585 false), (99, .fixed 586 false), (99, .fixed 588 false), (99, .fixed 593 false), (99, .fixed 594 false),
  (99, .fixed 596 false), (99, .fixed 600 false), (91, .fixed 609 false), (91, .fixed 610 false), (91, .fixed 612 false),
  (91, .fixed 616 false), (91, .fixed 624 false), (99, .fixed 1031 false), (99, .fixed 1035 false), (99, .fixed 1037 false),
  (99, .fixed 1038 false), (99, .fixed 1043 false), (99, .fixed 1045 false), (99, .fixed 1046 false), (99, .fixed 1049 false),
  (99, .fixed 1050 false), (99, .fixed 1052 false), (91, .fixed 1059 false), (91, .fixed 1061 false), (91, .fixed 1062 false),
  (91, .fixed 1065 false), (91, .fixed 1066 false), (91, .fixed 1068 false), (91, .fixed 1073 false), (91, .fixed 1074 false),
  (91, .fixed 1076 false), (91, .fixed 1080 false), (99, .fixed 1091 false), (99, .fixed 1093 false), (99, .fixed 1094 false),
  (99, .fixed 1097 false), (99, .fixed 1098 false), (99, .fixed 1100 false), (99, .fixed 1105 false), (99, .fixed 1106 false),
  (99, .fixed 1108 false), (99, .fixed 1112 false), (91, .fixed 1121 false), (91, .fixed 1122 false), (91, .fixed 1124 false),
  (91, .fixed 1128 false), (91, .fixed 1136 false)]

def sevenTree1Node4 : ShapeUnsat 11 sevenTree1Shape sevenTree1Fix4 :=
  .leaf sevenTree1Combo4 (lpPass_from_elevenFast sevenTree1Shape (shapeKnown 11 sevenTree1Shape) sevenTree1Fix4
    sevenTree1Combo4 sevenTree1Slots sevenTree1Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree1Node4

end UnionClosedBoundary.FiniteMask
