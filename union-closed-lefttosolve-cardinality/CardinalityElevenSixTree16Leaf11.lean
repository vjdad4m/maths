import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo11 : ShapeLPCombo 11 := [
  (124, .score 0), (124, .score 1), (124, .score 2), (77, .score 3), (178, .score 5),
  (134, .score 7), (120, .score 8), (120, .score 9), (397, .union 45 7), (484, .union 46 7),
  (38, .union 50 7), (651, .union 58 7), (481, .union 59 7), (365, .union 135 43), (88, .union 135 45),
  (400, .union 142 7), (60, .union 142 39), (418, .union 142 58), (393, .union 169 7), (393, .union 170 7),
  (393, .union 172 7), (1820, .union 176 7), (775, .union 177 15), (57, .union 178 7), (149, .union 180 49),
  (1507, .union 184 7), (370, .union 185 7), (370, .union 186 7), (370, .union 188 7), (79, .union 267 49),
  (292, .union 269 52), (155, .union 269 57), (251, .union 270 7), (91, .union 291 7), (91, .union 293 7),
  (91, .union 294 7), (516, .union 297 7), (516, .union 298 7), (516, .union 300 7), (683, .union 304 7),
  (640, .union 304 13), (1017, .union 308 7), (1630, .union 312 7), (519, .union 313 7), (519, .union 314 7),
  (519, .union 316 7), (881, .union 385 7), (362, .union 385 13), (112, .union 385 50), (362, .union 386 14),
  (362, .union 387 139), (482, .union 390 50), (467, .union 392 7), (1218, .union 392 49), (909, .union 393 7),
  (752, .union 396 7), (978, .union 416 7), (1114, .union 432 7), (27, .union 448 13), (401, .union 448 14),
  (222, .union 448 49), (222, .union 448 50), (126, .union 448 53), (100, .union 448 139), (117, .union 448 270),
  (651, .union 449 7), (418, .union 451 11), (481, .union 453 7), (2023, .union 456 7), (509, .union 460 7),
  (491, .union 460 13), (1114, .union 480 7), (1251, .union 496 7), (118, .union 1537 306), (964, .union 1537 386),
  (123, .union 1537 387), (1087, .union 1537 388), (42, .union 1538 60), (230, .union 1538 448), (662, .union 1538 449),
  (268, .union 1538 452), (998, .union 1538 457), (669, .union 1539 450), (1000, .union 1539 458), (1082, .union 1540 56),
  (505, .union 1540 58), (222, .union 1540 180), (392, .union 1540 305), (359, .union 1541 305), (1331, .union 1541 452),
  (308, .union 1542 177), (111, .union 1542 178), (268, .union 1542 388), (3, .union 1542 390), (909, .union 1542 394),
  (592, .union 1543 304), (741, .union 1544 51), (915, .union 1544 178), (952, .union 1544 306), (14, .union 1544 386),
  (188, .union 1545 308), (481, .union 1545 454), (2, .union 1545 457), (711, .union 1546 180), (342, .union 1546 270),
  (134, .union 1546 306), (484, .union 1546 389), (158, .union 1546 396), (285, .union 1546 449), (593, .union 1547 448),
  (219, .union 1548 53), (549, .union 1548 54), (930, .union 1548 450), (63, .union 1548 451), (1111, .union 1549 56),
  (411, .union 1550 305), (182, .union 1550 448), (947, .union 1568 7), (968, .union 1568 14), (753, .union 1569 7),
  (1087, .union 1570 11), (118, .union 1570 1548), (575, .union 1572 263), (630, .union 1572 1545), (1630, .union 1576 7),
  (519, .union 1577 7), (519, .union 1578 7), (519, .union 1580 7), (2039, .union 1584 7), (146, .union 1584 267),
  (44, .union 1584 305), (91, .union 1584 1542), (194, .union 1585 15), (91, .union 1585 1538), (91, .union 1585 1540),
  (776, .union 1586 267), (17, .union 1586 269), (569, .union 1586 1545), (1881, .union 1592 7), (21, .union 1594 1539),
  (234, .union 1594 1548), (1604, .union 1596 7), (222, .union 1664 49), (222, .union 1664 50), (472, .union 1664 53),
  (518, .union 1664 1547), (518, .union 1664 1550), (268, .union 1664 1594), (1362, .union 1665 1588), (1598, .union 1666 52),
  (143, .union 1667 54), (337, .union 1667 269), (357, .union 1668 53), (199, .union 1668 269), (291, .union 1668 270),
  (481, .union 1669 50), (481, .union 1670 54), (2023, .union 1672 7), (509, .union 1673 7), (325, .union 1673 51),
  (1114, .union 1696 7), (1251, .union 1712 7), (1353, .union 1792 7), (227, .union 1792 11), (211, .union 1792 13),
  (525, .union 1792 60), (288, .union 1793 50), (554, .union 1793 57), (878, .union 1793 141), (2, .union 1793 1585),
  (46, .union 1794 50), (890, .union 1794 57), (785, .union 1794 60), (72, .union 1795 51), (28, .union 1795 56),
  (416, .union 1795 139), (115, .union 1795 1545), (119, .union 1796 43), (35, .union 1796 51), (130, .union 1796 1545),
  (452, .union 1796 1569), (984, .union 1796 1585), (630, .union 1797 1674), (246, .union 1798 60), (15, .union 1798 386),
  (370, .union 1798 1674), (24, .union 1799 58), (373, .union 1799 1593), (1184, .union 1800 7), (481, .union 1800 61),
  (481, .union 1800 62), (149, .union 1801 1593), (1000, .union 1801 1676), (397, .union 1802 7), (752, .union 1802 1668),
  (747, .union 1804 7), (237, .union 1804 1665), (166, .union 1804 1673), (1236, .union 1824 7), (38, .union 1825 7),
  (38, .union 1826 7), (38, .union 1828 7), (558, .union 1832 7), (1400, .union 1840 7), (1630, .union 1920 7),
  (519, .union 1921 7), (519, .union 1922 7), (519, .union 1924 7), (1038, .union 1928 7), (1881, .union 1984 7),
  (523, .union 1985 7), (753, .union 1986 7), (523, .union 1988 7), (1136, .union 1992 7), (11000, .known 2047),
  (7401, .known 2046), (7401, .known 2045), (7401, .known 2043), (8392, .known 2039), (10000, .known 2031),
  (10000, .known 1983), (1330, .fixed 131 false), (1330, .fixed 133 false), (1330, .fixed 134 false), (1660, .fixed 137 false),
  (1660, .fixed 138 false), (1660, .fixed 140 false), (1425, .fixed 259 false), (1425, .fixed 261 false), (1425, .fixed 262 false),
  (1755, .fixed 265 false), (1755, .fixed 266 false), (1755, .fixed 268 false), (953, .fixed 161 false), (953, .fixed 162 false),
  (953, .fixed 164 false), (1284, .fixed 168 false), (1048, .fixed 289 false), (1048, .fixed 290 false), (1048, .fixed 292 false),
  (1379, .fixed 296 false), (1024, .fixed 35 false), (1024, .fixed 37 false), (1024, .fixed 38 false), (1354, .fixed 41 false),
  (1354, .fixed 42 false), (1354, .fixed 44 false), (56147, .fixed 7 true)]

def sixTree16Node11 : ShapeUnsat 11 sixTree16Shape sixTree16Fix11 :=
  .leaf sixTree16Combo11 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix11
    sixTree16Combo11 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node11

end UnionClosedBoundary.FiniteMask
