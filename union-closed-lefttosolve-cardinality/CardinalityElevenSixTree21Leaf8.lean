import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo8 : ShapeLPCombo 11 := [
  (10, .score 0), (6, .score 1), (6, .score 2), (18, .score 4), (20, .score 6),
  (10, .score 7), (19, .score 9), (10, .score 10), (14, .union 88 7), (74, .union 92 7),
  (52, .union 153 71), (90, .union 194 29), (12, .union 195 88), (58, .union 216 71), (53, .union 224 25),
  (92, .union 225 23), (167, .union 226 27), (22, .union 227 29), (2, .union 227 71), (103, .union 228 26),
  (9, .union 228 216), (5, .union 229 195), (12, .union 230 90), (43, .union 536 7), (31, .union 540 197),
  (26, .union 542 537), (163, .union 577 19), (163, .union 577 21), (187, .union 577 22), (45, .union 577 23),
  (3, .union 577 26), (28, .union 577 27), (232, .union 577 28), (15, .union 577 29), (197, .union 577 30),
  (151, .union 577 31), (13, .union 577 83), (13, .union 577 85), (44, .union 577 86), (59, .union 577 88),
  (71, .union 577 89), (80, .union 577 90), (42, .union 577 94), (146, .union 577 135), (102, .union 577 147),
  (102, .union 577 149), (133, .union 577 150), (42, .union 577 151), (205, .union 577 152), (92, .union 577 153),
  (191, .union 577 154), (113, .union 577 155), (191, .union 577 156), (113, .union 577 157), (151, .union 577 158),
  (43, .union 577 196), (64, .union 577 208), (12, .union 577 231), (71, .union 577 248), (26, .union 577 531),
  (26, .union 577 533), (57, .union 577 534), (115, .union 577 538), (21, .union 577 539), (26, .union 578 198),
  (5, .union 592 577), (40, .union 641 26), (21, .union 641 536), (29, .union 642 198), (122, .union 642 577),
  (28, .union 643 92), (79, .union 644 577), (30, .union 646 198), (92, .union 646 577), (29, .union 647 25),
  (74, .union 656 577), (22, .union 658 577), (55, .union 704 664), (15, .union 736 197), (201, .union 1031 577),
  (102, .union 1043 577), (102, .union 1045 577), (133, .union 1046 577), (42, .union 1047 577), (205, .union 1048 577),
  (40, .union 1049 519), (92, .union 1049 577), (2, .union 1049 581), (191, .union 1050 577), (113, .union 1051 577),
  (191, .union 1052 577), (113, .union 1053 577), (151, .union 1054 577), (10, .union 1089 25), (55, .union 1089 135),
  (17, .union 1089 153), (27, .union 1089 1049), (45, .union 1090 577), (82, .union 1090 580), (58, .union 1091 536),
  (69, .union 1092 577), (72, .union 1092 644), (5, .union 1093 93), (22, .union 1093 193), (51, .union 1093 194),
  (17, .union 1094 641), (91, .union 1094 645), (12, .union 1095 198), (51, .union 1104 7), (12, .union 1104 199),
  (9, .union 1106 577), (51, .union 1153 88), (10, .union 1153 90), (32, .union 1153 582), (26, .union 1153 664),
  (68, .union 1153 1112), (165, .union 1154 577), (45, .union 1154 578), (6, .union 1155 198), (123, .union 1155 577),
  (13, .union 1155 641), (210, .union 1156 577), (1, .union 1157 91), (5, .union 1157 519), (78, .union 1157 577),
  (11, .union 1157 578), (13, .union 1157 641), (8, .union 1157 1089), (197, .union 1158 577), (116, .union 1159 25),
  (6, .union 1159 198), (133, .union 1168 577), (98, .union 1172 577), (157, .union 1176 577), (114, .union 1216 577),
  (43, .union 1217 540), (3, .union 1218 91), (30, .union 1218 193), (41, .union 1218 736), (63, .union 1220 643),
  (132, .union 1248 577), (42, .union 1249 577), (79, .union 1250 577), (79, .union 1252 577), (4, .union 1537 31),
  (123, .union 1537 577), (42, .union 1538 540), (33, .union 1538 542), (77, .union 1538 577), (4, .union 1539 29),
  (39, .union 1539 228), (47, .union 1539 1157), (133, .union 1540 224), (18, .union 1540 230), (37, .union 1541 225),
  (54, .union 1541 577), (64, .union 1542 29), (21, .union 1542 541), (37, .union 1542 577), (29, .union 1543 30),
  (74, .union 1552 577), (22, .union 1554 577), (22, .union 1556 577), (81, .union 1560 519), (16, .union 1562 577),
  (16, .union 1564 577), (55, .union 1600 196), (90, .union 1601 230), (6, .union 1664 229), (67, .union 1664 240),
  (51, .union 1664 577), (15, .union 1665 228), (42, .union 1665 229), (32, .union 1666 7), (42, .union 1666 196),
  (26, .union 1668 7), (60, .union 1668 227), (2, .union 1668 579), (24, .union 1670 577), (61, .union 1792 195),
  (9, .union 1792 210), (25, .union 1792 1155), (3, .union 1792 1157), (98, .union 1792 1170), (86, .union 1793 26),
  (31, .union 1793 229), (24, .union 1793 536), (9, .union 1793 1108), (59, .union 1794 537), (121, .union 1794 577),
  (32, .union 1795 577), (68, .union 1795 1169), (7, .union 1796 225), (154, .union 1796 577), (19, .union 1796 1091),
  (65, .union 1797 193), (22, .union 1797 641), (13, .union 1797 1090), (138, .union 1798 577), (25, .union 1799 577),
  (81, .union 1808 577), (16, .union 1810 577), (16, .union 1812 577), (88, .union 1816 577), (10, .union 1820 577),
  (1, .union 1856 91), (32, .union 1856 197), (11, .union 1856 1220), (13, .union 1856 1666), (146, .union 1920 577),
  (58, .union 1921 577), (95, .union 1922 577), (95, .union 1924 577), (1100, .known 2047), (792, .known 2046),
  (864, .known 2045), (864, .known 2043), (1000, .known 2039), (1000, .known 2015), (1000, .known 1791),
  (144, .fixed 67 false), (144, .fixed 69 false), (168, .fixed 70 false), (213, .fixed 131 false), (213, .fixed 133 false),
  (237, .fixed 134 false), (154, .fixed 515 false), (154, .fixed 517 false), (178, .fixed 518 false), (213, .fixed 1027 false),
  (213, .fixed 1029 false), (237, .fixed 1030 false), (66, .fixed 81 false), (90, .fixed 82 false), (90, .fixed 84 false),
  (136, .fixed 145 false), (160, .fixed 146 false), (160, .fixed 148 false), (77, .fixed 529 false), (101, .fixed 530 false),
  (101, .fixed 532 false), (136, .fixed 1041 false), (160, .fixed 1042 false), (160, .fixed 1044 false), (8822, .fixed 577 true)]

def sixTree21Node8 : ShapeUnsat 11 sixTree21Shape sixTree21Fix8 :=
  .leaf sixTree21Combo8 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix8
    sixTree21Combo8 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node8

end UnionClosedBoundary.FiniteMask
