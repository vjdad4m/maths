import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo12 : ShapeLPCombo 11 := [
  (124, .score 0), (119, .score 1), (70, .score 2), (76, .score 3), (267, .score 5),
  (118, .score 7), (101, .score 8), (126, .score 9), (1921, .union 35 14), (952, .union 35 15),
  (166, .union 45 35), (215, .union 46 35), (385, .union 54 35), (441, .union 58 35), (1285, .union 60 35),
  (92, .union 61 35), (152, .union 62 35), (1116, .union 135 35), (1070, .union 139 35), (1506, .union 141 35),
  (1555, .union 142 35), (225, .union 172 14), (1286, .union 176 11), (18, .union 176 35), (5, .union 176 38),
  (420, .union 177 35), (469, .union 178 35), (905, .union 180 35), (859, .union 184 35), (163, .union 188 7),
  (410, .union 267 51), (455, .union 271 47), (380, .union 300 15), (344, .union 305 269), (502, .union 306 269),
  (123, .union 308 306), (783, .union 312 7), (231, .union 312 305), (354, .union 316 35), (704, .union 385 49),
  (123, .union 385 50), (77, .union 386 49), (140, .union 386 269), (990, .union 388 56), (147, .union 391 47),
  (760, .union 392 7), (182, .union 393 52), (938, .union 394 308), (623, .union 397 47), (634, .union 432 386),
  (1814, .union 448 13), (164, .union 448 15), (926, .union 453 263), (214, .union 454 392), (1008, .union 455 35),
  (195, .union 456 57), (421, .union 456 143), (168, .union 456 416), (531, .union 457 390), (1458, .union 458 52),
  (16, .union 459 35), (437, .union 460 416), (791, .union 460 457), (3251, .union 461 35), (930, .union 462 35),
  (623, .union 480 450), (268, .union 496 269), (628, .union 1537 304), (634, .union 1537 386), (988, .union 1537 388),
  (846, .union 1538 53), (326, .union 1538 270), (154, .union 1538 386), (568, .union 1538 449), (77, .union 1538 456),
  (77, .union 1539 390), (1053, .union 1539 393), (45, .union 1539 396), (605, .union 1540 57), (408, .union 1540 58),
  (730, .union 1540 267), (323, .union 1540 304), (1, .union 1540 385), (507, .union 1540 387), (54, .union 1540 452),
  (283, .union 1541 394), (980, .union 1541 396), (1281, .union 1542 389), (323, .union 1542 453), (708, .union 1543 456),
  (510, .union 1544 54), (85, .union 1544 267), (407, .union 1544 269), (1384, .union 1544 270), (205, .union 1544 453),
  (922, .union 1545 451), (476, .union 1545 452), (514, .union 1545 454), (159, .union 1545 456), (773, .union 1546 385),
  (1347, .union 1546 449), (1111, .union 1547 452), (338, .union 1548 387), (402, .union 1548 390), (696, .union 1548 396),
  (725, .union 1548 450), (396, .union 1548 496), (482, .union 1549 49), (763, .union 1549 460), (345, .union 1550 263),
  (732, .union 1550 392), (627, .union 1550 456), (306, .union 1551 454), (482, .union 1568 11), (293, .union 1568 13),
  (479, .union 1568 304), (350, .union 1569 450), (399, .union 1570 1549), (759, .union 1572 452), (76, .union 1572 457),
  (63, .union 1576 394), (267, .union 1576 450), (459, .union 1576 1543), (78, .union 1580 7), (505, .union 1584 1539),
  (561, .union 1584 1542), (317, .union 1585 1538), (853, .union 1592 1541), (2, .union 1596 35), (1177, .union 1664 50),
  (614, .union 1664 56), (493, .union 1664 448), (11, .union 1664 480), (403, .union 1665 1584), (377, .union 1665 1586),
  (910, .union 1665 1588), (1739, .union 1666 35), (646, .union 1667 35), (2175, .union 1668 35), (943, .union 1669 35),
  (236, .union 1669 392), (1239, .union 1670 35), (2129, .union 1672 35), (1123, .union 1673 35), (1183, .union 1674 35),
  (1716, .union 1676 35), (320, .union 1677 390), (391, .union 1678 35), (409, .union 1696 35), (1721, .union 1792 35),
  (650, .union 1792 37), (47, .union 1792 38), (18, .union 1793 7), (119, .union 1793 37), (338, .union 1793 38),
  (733, .union 1793 41), (156, .union 1793 271), (480, .union 1793 454), (12, .union 1794 35), (772, .union 1794 42),
  (1111, .union 1794 44), (837, .union 1795 35), (2331, .union 1796 35), (812, .union 1797 47), (389, .union 1797 1712),
  (1430, .union 1798 35), (2285, .union 1800 35), (1026, .union 1801 35), (288, .union 1801 398), (865, .union 1802 35),
  (418, .union 1802 38), (90, .union 1802 395), (1906, .union 1804 35), (952, .union 1805 35), (2326, .union 1806 35),
  (396, .union 1824 398), (169, .union 1824 1797), (1058, .union 1840 35), (1904, .union 1920 35), (848, .union 1921 35),
  (1062, .union 1922 35), (1441, .union 1924 35), (985, .union 1925 35), (67, .union 1926 35), (1385, .union 1928 35),
  (1326, .union 1932 35), (2710, .union 1984 35), (912, .union 1985 35), (983, .union 1986 35), (1667, .union 1988 35),
  (1546, .union 1992 35), (11000, .known 2047), (7388, .known 2046), (7503, .known 2045), (8520, .known 2043),
  (8413, .known 2039), (10000, .known 2031), (10000, .known 1983), (1472, .fixed 131 false), (1811, .fixed 133 false),
  (1849, .fixed 134 false), (1775, .fixed 137 false), (1814, .fixed 138 false), (2153, .fixed 140 false), (1593, .fixed 259 false),
  (1932, .fixed 261 false), (1971, .fixed 262 false), (1896, .fixed 265 false), (1935, .fixed 266 false), (2274, .fixed 268 false),
  (438, .fixed 161 false), (476, .fixed 162 false), (815, .fixed 164 false), (779, .fixed 168 false), (559, .fixed 289 false),
  (597, .fixed 290 false), (936, .fixed 292 false), (900, .fixed 296 false), (65931, .fixed 35 true)]

def sixTree16Node12 : ShapeUnsat 11 sixTree16Shape sixTree16Fix12 :=
  .leaf sixTree16Combo12 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix12
    sixTree16Combo12 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node12

end UnionClosedBoundary.FiniteMask
