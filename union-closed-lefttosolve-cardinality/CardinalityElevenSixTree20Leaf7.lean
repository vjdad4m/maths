import CardinalityElevenSixTree20Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree20Combo7 : ShapeLPCombo 11 := [
  (49, .score 0), (74, .score 1), (85, .score 2), (219, .score 4), (219, .score 6),
  (118, .score 8), (118, .score 9), (118, .score 10), (593, .union 81 71), (338, .union 84 7),
  (936, .union 88 7), (86, .union 89 31), (1093, .union 99 29), (292, .union 99 92), (844, .union 112 7),
  (293, .union 120 99), (438, .union 120 101), (330, .union 120 102), (312, .union 122 23), (91, .union 263 101),
  (380, .union 263 113), (392, .union 263 114), (532, .union 278 101), (92, .union 281 112), (292, .union 281 116),
  (940, .union 283 102), (55, .union 284 122), (91, .union 285 282), (476, .union 323 27), (214, .union 356 284),
  (91, .union 519 29), (176, .union 519 121), (162, .union 519 282), (872, .union 519 353), (568, .union 533 356),
  (818, .union 537 357), (411, .union 541 355), (760, .union 581 538), (532, .union 582 358), (111, .union 592 336),
  (358, .union 610 326), (352, .union 611 27), (91, .union 611 519), (497, .union 611 531), (64, .union 612 281),
  (321, .union 613 275), (496, .union 613 534), (258, .union 614 23), (89, .union 614 356), (192, .union 614 533),
  (582, .union 771 23), (512, .union 771 610), (675, .union 771 612), (657, .union 773 353), (657, .union 773 537),
  (356, .union 773 542), (7, .union 774 358), (55, .union 774 537), (940, .union 774 539), (183, .union 774 542),
  (468, .union 785 519), (613, .union 792 354), (461, .union 793 612), (147, .union 794 356), (35, .union 794 534),
  (60, .union 796 519), (240, .union 834 540), (140, .union 836 519), (461, .union 865 282), (1529, .union 1031 609),
  (587, .union 1045 282), (173, .union 1045 326), (430, .union 1046 610), (101, .union 1046 775), (245, .union 1049 124),
  (381, .union 1049 263), (337, .union 1049 355), (91, .union 1051 29), (468, .union 1053 833), (760, .union 1091 277),
  (192, .union 1094 355), (111, .union 1104 7), (683, .union 1121 775), (706, .union 1121 1050), (256, .union 1122 774),
  (381, .union 1122 1051), (539, .union 1124 1054), (818, .union 1125 263), (539, .union 1126 275), (931, .union 1283 284),
  (450, .union 1283 1093), (371, .union 1285 1049), (340, .union 1285 1094), (163, .union 1285 1123), (394, .union 1285 1124),
  (664, .union 1286 1122), (777, .union 1286 1123), (860, .union 1287 579), (124, .union 1297 27), (285, .union 1297 29),
  (470, .union 1304 121), (388, .union 1304 1283), (51, .union 1304 1287), (101, .union 1346 540), (139, .union 1346 541),
  (140, .union 1348 354), (207, .union 1376 541), (199, .union 1377 531), (262, .union 1377 1093), (182, .union 1378 356),
  (60, .union 1380 541), (285, .union 1539 354), (222, .union 1539 864), (349, .union 1539 1053), (128, .union 1539 1124),
  (140, .union 1539 1300), (461, .union 1539 1305), (182, .union 1539 1306), (390, .union 1541 864), (60, .union 1541 868),
  (657, .union 1541 1052), (139, .union 1541 1124), (240, .union 1541 1298), (195, .union 1542 1049), (544, .union 1542 1052),
  (702, .union 1542 1376), (860, .union 1543 540), (251, .union 1543 1345), (468, .union 1553 1051), (240, .union 1554 1031),
  (47, .union 1556 1093), (93, .union 1556 1287), (292, .union 1560 1031), (401, .union 1560 1285), (217, .union 1560 1345),
  (461, .union 1561 285), (182, .union 1562 1541), (60, .union 1564 281), (468, .union 1601 281), (240, .union 1602 113),
  (140, .union 1604 1121), (553, .union 1632 281), (296, .union 1632 864), (60, .union 1632 1308), (110, .union 1633 103),
  (100, .union 1633 1091), (182, .union 1634 103), (60, .union 1636 101), (310, .union 1792 7), (416, .union 1792 82),
  (262, .union 1792 354), (296, .union 1792 792), (182, .union 1792 866), (59, .union 1792 1297), (355, .union 1793 90),
  (700, .union 1793 101), (323, .union 1793 102), (1004, .union 1794 103), (145, .union 1794 325), (615, .union 1795 325),
  (140, .union 1795 788), (798, .union 1796 1043), (251, .union 1796 1633), (92, .union 1797 323), (541, .union 1797 538),
  (62, .union 1798 27), (292, .union 1798 323), (260, .union 1920 29), (1210, .union 1920 31), (240, .union 1920 786),
  (107, .union 1920 1287), (791, .union 1921 30), (242, .union 1921 99), (539, .union 1921 286), (558, .union 1922 71),
  (534, .union 1922 89), (37, .union 1922 90), (164, .union 1922 531), (801, .union 1923 30), (906, .union 1924 27),
  (265, .union 1924 285), (62, .union 1925 1043), (595, .union 1925 1050), (327, .union 1926 775), (11000, .known 2047),
  (8971, .known 2046), (8439, .known 2045), (8206, .known 2043), (10000, .known 2039), (10000, .known 2015),
  (10000, .known 1919), (1300, .fixed 273 false), (1123, .fixed 274 false), (1045, .fixed 276 false), (1300, .fixed 321 false),
  (1123, .fixed 322 false), (1045, .fixed 324 false), (1300, .fixed 529 false), (1123, .fixed 530 false), (1045, .fixed 532 false),
  (1300, .fixed 577 false), (1123, .fixed 578 false), (1045, .fixed 580 false), (1300, .fixed 1041 false), (1123, .fixed 1042 false),
  (1045, .fixed 1044 false), (1300, .fixed 1089 false), (1123, .fixed 1090 false), (1045, .fixed 1092 false), (2312, .fixed 259 false),
  (2234, .fixed 261 false), (2057, .fixed 262 false), (2312, .fixed 515 false), (2234, .fixed 517 false), (2057, .fixed 518 false),
  (2312, .fixed 1027 false), (2234, .fixed 1029 false), (2057, .fixed 1030 false), (2007, .fixed 769 false), (1830, .fixed 770 false),
  (1752, .fixed 772 false), (2007, .fixed 1281 false), (1830, .fixed 1282 false), (1752, .fixed 1284 false), (2007, .fixed 1537 false),
  (1830, .fixed 1538 false), (1752, .fixed 1540 false), (1605, .fixed 19 false), (1527, .fixed 21 false), (1350, .fixed 22 false),
  (1605, .fixed 67 false), (1527, .fixed 69 false), (1350, .fixed 70 false), (2125, .fixed 25 false), (1948, .fixed 26 false),
  (1870, .fixed 28 false), (2125, .fixed 97 false), (1948, .fixed 98 false), (1870, .fixed 100 false), (1643, .fixed 280 false),
  (1643, .fixed 352 false), (1643, .fixed 536 false), (1643, .fixed 608 false), (1643, .fixed 1048 false), (1643, .fixed 1120 false),
  (818, .fixed 784 false), (818, .fixed 832 false), (818, .fixed 1296 false), (818, .fixed 1344 false), (818, .fixed 1552 false),
  (818, .fixed 1600 false)]

def sixTree20Node7 : ShapeUnsat 11 sixTree20Shape sixTree20Fix7 :=
  .leaf sixTree20Combo7 (lpPass_from_elevenFast sixTree20Shape (shapeKnown 11 sixTree20Shape) sixTree20Fix7
    sixTree20Combo7 sixTree20Slots sixTree20Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree20Node7

end UnionClosedBoundary.FiniteMask
