import CardinalityElevenSixTree7Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree7Combo2 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (27, .score 6), (19, .score 9), (19, .score 10), (32, .union 74 23), (49, .union 85 27),
  (18, .union 92 31), (9, .union 105 70), (9, .union 108 30), (62, .union 108 31), (9, .union 112 27),
  (9, .union 113 70), (60, .union 114 29), (9, .union 116 29), (38, .union 519 90), (67, .union 519 113),
  (35, .union 519 120), (109, .union 523 73), (2, .union 523 74), (22, .union 523 116), (15, .union 525 86),
  (76, .union 525 103), (49, .union 525 107), (26, .union 526 71), (76, .union 526 115), (38, .union 526 117),
  (7, .union 527 74), (77, .union 527 81), (96, .union 531 82), (1, .union 531 90), (43, .union 531 110),
  (64, .union 533 76), (76, .union 533 121), (61, .union 534 67), (51, .union 534 76), (27, .union 534 107),
  (36, .union 535 75), (4, .union 535 105), (44, .union 535 122), (74, .union 537 74), (22, .union 537 85),
  (44, .union 537 112), (46, .union 538 71), (71, .union 538 77), (23, .union 538 78), (51, .union 539 109),
  (14, .union 539 114), (19, .union 539 116), (6, .union 540 73), (134, .union 540 102), (84, .union 541 116),
  (71, .union 542 89), (12, .union 542 122), (29, .union 577 31), (29, .union 578 29), (29, .union 580 29),
  (3, .union 584 30), (25, .union 584 67), (29, .union 592 67), (16, .union 608 30), (35, .union 608 75),
  (25, .union 608 118), (22, .union 609 31), (13, .union 610 31), (10, .union 610 117), (22, .union 612 118),
  (22, .union 616 27), (22, .union 624 27), (115, .union 1031 84), (25, .union 1031 109), (18, .union 1035 86),
  (29, .union 1035 117), (86, .union 1035 120), (7, .union 1035 523), (134, .union 1037 99), (6, .union 1037 106),
  (120, .union 1038 105), (20, .union 1038 113), (71, .union 1039 83), (12, .union 1039 124), (127, .union 1043 106),
  (13, .union 1043 120), (97, .union 1045 70), (32, .union 1045 90), (2, .union 1045 104), (9, .union 1045 113),
  (88, .union 1046 98), (84, .union 1047 100), (6, .union 1049 69), (134, .union 1049 101), (82, .union 1050 97),
  (19, .union 1050 98), (40, .union 1050 108), (19, .union 1051 86), (31, .union 1051 88), (33, .union 1051 110),
  (57, .union 1052 98), (23, .union 1052 108), (60, .union 1052 114), (84, .union 1053 88), (20, .union 1054 122),
  (64, .union 1054 124), (2, .union 1089 27), (27, .union 1089 69), (29, .union 1090 100), (29, .union 1092 104),
  (29, .union 1096 31), (29, .union 1104 100), (77, .union 1120 29), (22, .union 1121 15), (22, .union 1122 30),
  (22, .union 1124 30), (22, .union 1128 30), (22, .union 1136 104), (82, .union 1537 69), (7, .union 1538 30),
  (23, .union 1538 100), (52, .union 1538 1046), (29, .union 1539 92), (82, .union 1540 97), (29, .union 1541 27),
  (28, .union 1542 113), (82, .union 1544 104), (29, .union 1545 112), (3, .union 1546 15), (25, .union 1546 92),
  (1, .union 1546 113), (29, .union 1548 31), (82, .union 1552 112), (29, .union 1553 30), (29, .union 1554 118),
  (29, .union 1556 104), (29, .union 1560 29), (74, .union 1920 15), (79, .union 1920 27), (52, .union 1921 15),
  (48, .union 1921 78), (100, .union 1922 15), (19, .union 1923 82), (100, .union 1924 23), (19, .union 1925 29),
  (19, .union 1926 23), (100, .union 1928 30), (19, .union 1929 31), (19, .union 1930 27), (19, .union 1932 81),
  (100, .union 1936 23), (19, .union 1937 30), (19, .union 1938 81), (19, .union 1940 27), (19, .union 1944 86),
  (1100, .known 2047), (855, .known 2046), (855, .known 2045), (855, .known 2043), (855, .known 2039),
  (855, .known 2031), (1000, .known 2015), (168, .fixed 515 false), (168, .fixed 517 false), (168, .fixed 518 false),
  (168, .fixed 521 false), (168, .fixed 522 false), (168, .fixed 524 false), (168, .fixed 529 false), (168, .fixed 530 false),
  (168, .fixed 532 false), (168, .fixed 536 false), (168, .fixed 1027 false), (168, .fixed 1029 false), (168, .fixed 1030 false),
  (168, .fixed 1033 false), (168, .fixed 1034 false), (168, .fixed 1036 false), (168, .fixed 1041 false), (168, .fixed 1042 false),
  (168, .fixed 1044 false), (168, .fixed 1048 false), (255, .fixed 7 false), (255, .fixed 11 false), (255, .fixed 13 false),
  (255, .fixed 14 false), (255, .fixed 19 false), (255, .fixed 21 false), (255, .fixed 22 false), (255, .fixed 25 false),
  (255, .fixed 26 false), (255, .fixed 28 false)]

def sixTree7Node2 : ShapeUnsat 11 sixTree7Shape sixTree7Fix2 :=
  .leaf sixTree7Combo2 (lpPass_from_elevenFast sixTree7Shape (shapeKnown 11 sixTree7Shape) sixTree7Fix2
    sixTree7Combo2 sixTree7Slots sixTree7Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree7Node2

end UnionClosedBoundary.FiniteMask
