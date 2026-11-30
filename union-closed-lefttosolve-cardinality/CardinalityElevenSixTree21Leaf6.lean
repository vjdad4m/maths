import CardinalityElevenSixTree21Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree21Combo6 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (28, .score 4), (19, .score 6),
  (10, .score 7), (10, .score 9), (10, .score 10), (164, .union 88 7), (82, .union 88 19),
  (102, .union 88 21), (102, .union 88 22), (74, .union 88 29), (15, .union 88 30), (37, .union 88 71),
  (210, .union 135 88), (25, .union 147 88), (25, .union 149 88), (82, .union 152 7), (52, .union 152 71),
  (91, .union 153 88), (91, .union 154 88), (91, .union 156 88), (101, .union 195 88), (101, .union 197 88),
  (101, .union 198 88), (20, .union 224 19), (117, .union 224 27), (43, .union 224 29), (13, .union 224 30),
  (24, .union 225 26), (144, .union 225 88), (24, .union 226 28), (144, .union 226 88), (143, .union 227 88),
  (24, .union 228 26), (144, .union 228 88), (240, .union 229 88), (112, .union 230 88), (28, .union 231 88),
  (210, .union 519 88), (25, .union 531 88), (25, .union 533 88), (25, .union 534 88), (39, .union 536 23),
  (94, .union 536 93), (91, .union 537 88), (91, .union 538 88), (19, .union 539 88), (91, .union 540 88),
  (19, .union 541 88), (19, .union 542 88), (101, .union 579 88), (101, .union 581 88), (101, .union 582 88),
  (32, .union 583 88), (184, .union 643 88), (184, .union 645 88), (184, .union 646 88), (133, .union 647 88),
  (12, .union 656 28), (49, .union 656 88), (12, .union 664 25), (53, .union 664 88), (4, .union 704 26),
  (73, .union 704 28), (44, .union 704 88), (75, .union 705 88), (75, .union 706 88), (75, .union 708 88),
  (141, .union 736 88), (81, .union 737 88), (81, .union 738 88), (81, .union 740 88), (210, .union 1031 88),
  (25, .union 1043 88), (25, .union 1045 88), (25, .union 1046 88), (11, .union 1048 23), (38, .union 1048 71),
  (8, .union 1048 89), (8, .union 1048 90), (8, .union 1048 92), (35, .union 1048 94), (25, .union 1048 150),
  (91, .union 1049 88), (91, .union 1050 88), (19, .union 1051 88), (106, .union 1052 88), (19, .union 1053 88),
  (19, .union 1054 88), (101, .union 1091 88), (101, .union 1093 88), (101, .union 1094 88), (32, .union 1095 88),
  (184, .union 1155 88), (184, .union 1157 88), (184, .union 1158 88), (133, .union 1159 88), (12, .union 1168 25),
  (49, .union 1168 88), (65, .union 1176 88), (90, .union 1216 25), (31, .union 1216 88), (75, .union 1217 88),
  (75, .union 1218 88), (75, .union 1220 88), (141, .union 1248 88), (81, .union 1249 88), (81, .union 1250 88),
  (81, .union 1252 88), (184, .union 1539 88), (184, .union 1541 88), (184, .union 1542 88), (133, .union 1543 88),
  (12, .union 1552 26), (49, .union 1552 88), (12, .union 1560 25), (12, .union 1560 28), (40, .union 1560 88),
  (3, .union 1600 25), (62, .union 1600 26), (56, .union 1600 88), (75, .union 1601 88), (75, .union 1602 88),
  (75, .union 1604 88), (185, .union 1664 88), (158, .union 1665 88), (158, .union 1666 88), (101, .union 1667 88),
  (158, .union 1668 88), (101, .union 1670 88), (49, .union 1728 88), (51, .union 1792 31), (181, .union 1792 88),
  (25, .union 1792 199), (250, .union 1793 88), (250, .union 1794 88), (214, .union 1795 88), (4, .union 1796 26),
  (246, .union 1796 88), (214, .union 1797 88), (214, .union 1798 88), (148, .union 1799 88), (24, .union 1808 25),
  (24, .union 1808 26), (17, .union 1808 1760), (24, .union 1816 28), (13, .union 1816 157), (32, .union 1816 1760),
  (89, .union 1856 30), (19, .union 1856 155), (6, .union 1856 157), (19, .union 1856 158), (7, .union 1856 199),
  (4, .union 1857 28), (77, .union 1857 88), (4, .union 1858 28), (77, .union 1858 88), (81, .union 1860 88),
  (224, .union 1920 88), (182, .union 1921 88), (182, .union 1922 88), (182, .union 1924 88), (49, .union 1984 88),
  (49, .union 2016 88), (1100, .known 2047), (846, .known 2046), (846, .known 2045), (846, .known 2043),
  (1000, .known 2039), (1000, .known 2015), (1000, .known 1791), (161, .fixed 67 false), (161, .fixed 69 false),
  (161, .fixed 70 false), (226, .fixed 131 false), (226, .fixed 133 false), (226, .fixed 134 false), (226, .fixed 515 false),
  (226, .fixed 517 false), (226, .fixed 518 false), (226, .fixed 1027 false), (226, .fixed 1029 false), (226, .fixed 1030 false),
  (17, .fixed 81 false), (17, .fixed 82 false), (17, .fixed 84 false), (82, .fixed 145 false), (82, .fixed 146 false),
  (82, .fixed 148 false), (82, .fixed 529 false), (82, .fixed 530 false), (82, .fixed 532 false), (82, .fixed 1041 false),
  (82, .fixed 1042 false), (82, .fixed 1044 false), (141, .fixed 577 false), (141, .fixed 578 false), (141, .fixed 580 false),
  (206, .fixed 641 false), (206, .fixed 642 false), (206, .fixed 644 false), (141, .fixed 1089 false), (141, .fixed 1090 false),
  (141, .fixed 1092 false), (206, .fixed 1153 false), (206, .fixed 1154 false), (206, .fixed 1156 false), (141, .fixed 193 false),
  (141, .fixed 194 false), (141, .fixed 196 false), (206, .fixed 1537 false), (206, .fixed 1538 false), (206, .fixed 1540 false),
  (11878, .fixed 88 true)]

def sixTree21Node6 : ShapeUnsat 11 sixTree21Shape sixTree21Fix6 :=
  .leaf sixTree21Combo6 (lpPass_from_elevenFast sixTree21Shape (shapeKnown 11 sixTree21Shape) sixTree21Fix6
    sixTree21Combo6 sixTree21Slots sixTree21Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree21Node6

end UnionClosedBoundary.FiniteMask
