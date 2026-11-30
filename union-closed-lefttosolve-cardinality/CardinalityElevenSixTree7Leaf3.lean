import CardinalityElevenSixTree7Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree7Combo3 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (7, .score 3), (7, .score 4),
  (22, .score 6), (13, .score 9), (13, .score 10), (33, .union 69 7), (15, .union 73 7),
  (37, .union 73 26), (29, .union 74 19), (113, .union 76 7), (113, .union 81 7), (15, .union 82 7),
  (66, .union 82 14), (63, .union 84 25), (3, .union 85 77), (152, .union 88 7), (53, .union 89 7),
  (45, .union 92 7), (57, .union 97 26), (19, .union 98 25), (28, .union 99 28), (54, .union 100 26),
  (51, .union 101 7), (160, .union 104 7), (10, .union 104 19), (32, .union 106 22), (87, .union 112 13),
  (87, .union 112 15), (29, .union 114 7), (130, .union 116 7), (181, .union 120 7), (38, .union 519 11),
  (3, .union 519 23), (19, .union 523 114), (72, .union 523 121), (18, .union 525 83), (73, .union 525 100),
  (40, .union 526 69), (30, .union 526 74), (5, .union 526 82), (15, .union 526 89), (91, .union 531 105),
  (18, .union 533 78), (10, .union 533 107), (63, .union 533 108), (8, .union 534 101), (10, .union 534 117),
  (72, .union 534 122), (92, .union 537 7), (50, .union 537 84), (104, .union 538 97), (27, .union 538 112),
  (10, .union 538 118), (24, .union 539 98), (5, .union 540 7), (18, .union 540 75), (1, .union 540 85),
  (80, .union 540 102), (27, .union 540 106), (10, .union 540 115), (24, .union 541 7), (24, .union 542 7),
  (66, .union 577 7), (67, .union 578 7), (67, .union 580 7), (106, .union 584 7), (9, .union 585 7),
  (9, .union 586 7), (9, .union 588 7), (106, .union 592 7), (59, .union 600 7), (154, .union 608 7),
  (19, .union 609 7), (1, .union 609 21), (52, .union 609 98), (62, .union 610 14), (10, .union 610 67),
  (71, .union 612 7), (122, .union 616 7), (122, .union 624 7), (41, .union 1031 73), (23, .union 1035 92),
  (68, .union 1035 108), (20, .union 1037 73), (18, .union 1037 86), (8, .union 1037 90), (10, .union 1037 109),
  (35, .union 1037 124), (52, .union 1038 99), (39, .union 1038 114), (60, .union 1043 90), (9, .union 1043 104),
  (22, .union 1043 105), (20, .union 1045 101), (70, .union 1045 106), (73, .union 1046 70), (18, .union 1046 105),
  (66, .union 1049 98), (34, .union 1049 100), (33, .union 1049 114), (9, .union 1049 594), (141, .union 1050 7),
  (2, .union 1051 7), (21, .union 1051 104), (130, .union 1052 113), (11, .union 1052 114), (24, .union 1053 74),
  (13, .union 1054 74), (10, .union 1054 110), (67, .union 1089 7), (66, .union 1090 7), (1, .union 1090 14),
  (67, .union 1092 7), (106, .union 1096 7), (9, .union 1100 7), (106, .union 1104 7), (9, .union 1105 7),
  (59, .union 1112 7), (154, .union 1120 7), (19, .union 1121 7), (52, .union 1121 26), (71, .union 1122 23),
  (71, .union 1124 7), (122, .union 1128 7), (122, .union 1136 7), (27, .union 1537 7), (48, .union 1537 11),
  (48, .union 1537 13), (83, .union 1538 7), (41, .union 1538 14), (32, .union 1539 27), (48, .union 1540 22),
  (75, .union 1540 29), (32, .union 1541 25), (32, .union 1542 25), (155, .union 1544 7), (8, .union 1544 14),
  (74, .union 1545 7), (9, .union 1545 23), (64, .union 1546 25), (19, .union 1546 29), (43, .union 1548 21),
  (39, .union 1548 27), (163, .union 1552 7), (34, .union 1553 30), (34, .union 1553 31), (14, .union 1553 85),
  (66, .union 1554 7), (16, .union 1554 11), (48, .union 1556 21), (6, .union 1556 25), (28, .union 1556 124),
  (133, .union 1560 7), (60, .union 1600 7), (63, .union 1632 7), (74, .union 1920 11), (41, .union 1920 13),
  (56, .union 1920 29), (32, .union 1920 30), (54, .union 1920 67), (15, .union 1921 26), (151, .union 1921 28),
  (27, .union 1922 7), (55, .union 1922 27), (84, .union 1922 30), (15, .union 1923 77), (9, .union 1923 593),
  (141, .union 1924 7), (15, .union 1924 22), (9, .union 1924 1106), (24, .union 1925 27), (24, .union 1926 28),
  (227, .union 1928 7), (53, .union 1929 19), (17, .union 1929 23), (27, .union 1929 82), (88, .union 1930 7),
  (9, .union 1930 67), (80, .union 1932 22), (17, .union 1932 74), (218, .union 1936 7), (9, .union 1936 21),
  (84, .union 1937 19), (13, .union 1937 28), (97, .union 1938 7), (13, .union 1940 15), (75, .union 1940 21),
  (9, .union 1940 124), (169, .union 1944 7), (66, .union 1984 7), (69, .union 2016 7), (1100, .known 2047),
  (737, .known 2046), (737, .known 2045), (737, .known 2043), (855, .known 2039), (855, .known 2031),
  (1000, .known 2015), (130, .fixed 515 false), (130, .fixed 517 false), (130, .fixed 518 false), (169, .fixed 521 false),
  (169, .fixed 522 false), (169, .fixed 524 false), (169, .fixed 529 false), (169, .fixed 530 false), (169, .fixed 532 false),
  (209, .fixed 536 false), (130, .fixed 1027 false), (130, .fixed 1029 false), (130, .fixed 1030 false), (169, .fixed 1033 false),
  (169, .fixed 1034 false), (169, .fixed 1036 false), (169, .fixed 1041 false), (169, .fixed 1042 false), (169, .fixed 1044 false),
  (209, .fixed 1048 false), (5126, .fixed 7 true)]

def sixTree7Node3 : ShapeUnsat 11 sixTree7Shape sixTree7Fix3 :=
  .leaf sixTree7Combo3 (lpPass_from_elevenFast sixTree7Shape (shapeKnown 11 sixTree7Shape) sixTree7Fix3
    sixTree7Combo3 sixTree7Slots sixTree7Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree7Node3

end UnionClosedBoundary.FiniteMask
