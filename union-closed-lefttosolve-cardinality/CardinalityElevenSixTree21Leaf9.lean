import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo9 : ShapeLPCombo 11 := [
  (9, .score 0), (7, .score 1), (7, .score 2), (26, .score 4), (18, .score 6),
  (11, .score 7), (11, .score 9), (11, .score 10), (148, .union 81 7), (124, .union 81 30),
  (56, .union 81 31), (38, .union 84 81), (11, .union 88 19), (26, .union 88 22), (36, .union 88 29),
  (15, .union 88 30), (15, .union 89 19), (40, .union 90 81), (35, .union 92 81), (191, .union 135 81),
  (66, .union 145 7), (8, .union 145 71), (92, .union 146 81), (20, .union 147 28), (89, .union 148 81),
  (15, .union 149 81), (97, .union 152 81), (42, .union 152 82), (20, .union 153 22), (18, .union 153 23),
  (21, .union 153 71), (17, .union 153 81), (3, .union 153 87), (104, .union 154 81), (100, .union 156 81),
  (44, .union 193 27), (84, .union 193 81), (15, .union 194 21), (73, .union 194 22), (16, .union 194 25),
  (43, .union 194 81), (39, .union 195 26), (52, .union 195 81), (55, .union 196 25), (89, .union 196 81),
  (11, .union 197 26), (75, .union 197 27), (111, .union 198 81), (11, .union 208 26), (14, .union 224 25),
  (65, .union 224 26), (116, .union 224 28), (37, .union 225 23), (114, .union 225 81), (44, .union 226 26),
  (131, .union 226 81), (100, .union 227 81), (28, .union 228 19), (143, .union 228 81), (94, .union 229 81),
  (124, .union 230 81), (56, .union 578 530), (43, .union 581 542), (15, .union 592 580), (4, .union 641 533),
  (30, .union 641 537), (22, .union 641 580), (104, .union 643 540), (77, .union 644 529), (17, .union 645 531),
  (78, .union 645 582), (15, .union 656 641), (28, .union 656 645), (9, .union 658 81), (17, .union 664 643),
  (44, .union 704 519), (17, .union 705 578), (5, .union 737 600), (9, .union 740 645), (19, .union 1031 536),
  (55, .union 1031 537), (85, .union 1031 577), (10, .union 1041 530), (44, .union 1042 578), (42, .union 1042 738),
  (16, .union 1044 533), (11, .union 1045 706), (15, .union 1046 539), (94, .union 1048 580), (10, .union 1048 641),
  (66, .union 1049 519), (13, .union 1049 644), (19, .union 1051 1031), (13, .union 1053 646), (43, .union 1054 708),
  (26, .union 1089 641), (43, .union 1089 642), (4, .union 1090 578), (70, .union 1090 644), (95, .union 1091 642),
  (35, .union 1092 704), (60, .union 1092 1044), (38, .union 1092 1048), (66, .union 1093 538), (4, .union 1093 539),
  (16, .union 1093 646), (52, .union 1094 664), (63, .union 1094 740), (5, .union 1153 532), (13, .union 1153 541),
  (1, .union 1153 578), (38, .union 1153 582), (20, .union 1153 708), (10, .union 1153 1042), (9, .union 1153 1045),
  (17, .union 1153 1090), (14, .union 1153 1092), (124, .union 1154 536), (63, .union 1154 642), (15, .union 1154 1104),
  (20, .union 1155 150), (140, .union 1155 736), (43, .union 1156 538), (53, .union 1156 737), (103, .union 1156 1050),
  (95, .union 1157 579), (60, .union 1157 1090), (47, .union 1158 577), (39, .union 1158 705), (16, .union 1158 1044),
  (29, .union 1158 1046), (44, .union 1158 1089), (5, .union 1158 1112), (50, .union 1168 641), (15, .union 1168 1153),
  (5, .union 1172 81), (69, .union 1176 706), (20, .union 1216 150), (30, .union 1216 530), (30, .union 1216 578),
  (23, .union 1216 645), (17, .union 1216 1031), (12, .union 1217 708), (27, .union 1218 641), (44, .union 1218 738),
  (9, .union 1218 740), (8, .union 1220 1089), (85, .union 1248 519), (55, .union 1248 646), (56, .union 1249 646),
  (1, .union 1249 708), (48, .union 1250 581), (39, .union 1250 643), (39, .union 1252 646), (7, .union 1252 704),
  (35, .union 1252 1153), (7, .union 1537 531), (87, .union 1537 532), (17, .union 1537 580), (34, .union 1537 704),
  (11, .union 1537 1041), (24, .union 1537 1043), (6, .union 1537 1050), (44, .union 1538 534), (37, .union 1538 644),
  (56, .union 1538 1041), (67, .union 1538 1220), (22, .union 1539 647), (21, .union 1539 656), (6, .union 1539 1049),
  (104, .union 1539 1052), (11, .union 1539 1089), (201, .union 1540 81), (160, .union 1541 81), (184, .union 1542 81),
  (111, .union 1543 81), (65, .union 1552 81), (3, .union 1552 647), (14, .union 1554 81), (9, .union 1556 71),
  (74, .union 1560 81), (6, .union 1562 1093), (24, .union 1600 7), (100, .union 1600 81), (60, .union 1601 81),
  (88, .union 1602 81), (7, .union 1604 81), (73, .union 1604 1159), (174, .union 1664 81), (125, .union 1665 81),
  (213, .union 1666 81), (68, .union 1667 81), (145, .union 1668 81), (130, .union 1670 81), (45, .union 1728 81),
  (44, .union 1760 1217), (30, .union 1792 19), (213, .union 1792 81), (9, .union 1792 1170), (70, .union 1793 21),
  (17, .union 1793 28), (79, .union 1793 29), (26, .union 1793 583), (33, .union 1793 1159), (18, .union 1794 25),
  (88, .union 1794 71), (143, .union 1794 81), (190, .union 1795 81), (49, .union 1796 25), (196, .union 1796 81),
  (14, .union 1797 28), (170, .union 1797 81), (214, .union 1798 81), (122, .union 1799 81), (21, .union 1808 19),
  (16, .union 1808 21), (37, .union 1808 158), (6, .union 1810 1153), (79, .union 1816 81), (13, .union 1856 155),
  (8, .union 1856 157), (21, .union 1856 199), (16, .union 1856 231), (61, .union 1856 647), (26, .union 1856 1095),
  (63, .union 1857 81), (92, .union 1858 81), (67, .union 1860 81), (19, .union 1860 647), (209, .union 1920 81),
  (142, .union 1921 81), (171, .union 1922 81), (166, .union 1924 81), (44, .union 1984 81), (43, .union 2016 81),
  (1100, .known 2047), (803, .known 2046), (860, .known 2045), (849, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (1000, .known 1791), (159, .fixed 67 false), (156, .fixed 69 false), (175, .fixed 70 false),
  (210, .fixed 131 false), (206, .fixed 133 false), (225, .fixed 134 false), (213, .fixed 515 false), (210, .fixed 517 false),
  (229, .fixed 518 false), (213, .fixed 1027 false), (210, .fixed 1029 false), (229, .fixed 1030 false), (6515, .fixed 81 true)]

def sixTree21Node9 : ShapeUnsat 11 sixTree21Shape sixTree21Fix9 :=
  .leaf sixTree21Combo9 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix9
    sixTree21Combo9 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node9

end UnionClosedBoundary.FiniteMask
