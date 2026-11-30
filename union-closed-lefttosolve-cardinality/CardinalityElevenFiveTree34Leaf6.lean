import CardinalityElevenFiveTree34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree34Combo6 : ShapeLPCombo 11 := [
  (120, .score 0), (120, .score 1), (101, .score 2), (215, .score 4), (106, .score 5),
  (120, .score 7), (114, .score 8), (104, .score 9), (385, .union 37 19), (686, .union 38 19),
  (216, .union 39 19), (1148, .union 56 7), (34, .union 61 19), (34, .union 62 19), (832, .union 131 58),
  (649, .union 131 60), (908, .union 133 49), (710, .union 133 57), (908, .union 134 50), (600, .union 134 56),
  (110, .union 134 60), (315, .union 135 57), (192, .union 135 58), (119, .union 145 53), (170, .union 146 38),
  (204, .union 146 52), (441, .union 146 60), (256, .union 148 37), (1497, .union 161 19), (236, .union 162 7),
  (1211, .union 164 19), (978, .union 165 19), (978, .union 166 19), (1028, .union 184 19), (301, .union 259 164),
  (263, .union 261 162), (59, .union 262 162), (576, .union 289 19), (856, .union 291 19), (1028, .union 292 19),
  (1031, .union 293 19), (1031, .union 294 19), (1081, .union 312 19), (103, .union 316 19), (1525, .union 385 19),
  (52, .union 386 19), (108, .union 386 38), (381, .union 387 35), (1460, .union 388 19), (912, .union 389 19),
  (890, .union 390 19), (1620, .union 416 19), (860, .union 417 19), (860, .union 418 19), (1035, .union 420 19),
  (230, .union 448 7), (1405, .union 448 19), (542, .union 448 35), (550, .union 450 19), (1993, .union 452 19),
  (1004, .union 453 19), (844, .union 454 19), (1940, .union 480 19), (939, .union 481 19), (1154, .union 484 313),
  (85, .union 1537 273), (510, .union 1537 386), (23, .union 1537 390), (56, .union 1537 404), (666, .union 1537 451),
  (962, .union 1537 464), (219, .union 1538 261), (85, .union 1538 274), (188, .union 1538 289), (744, .union 1538 304),
  (859, .union 1538 400), (92, .union 1538 450), (413, .union 1539 162), (201, .union 1539 164), (910, .union 1539 176),
  (43, .union 1539 263), (175, .union 1539 308), (160, .union 1539 454), (167, .union 1540 35), (725, .union 1540 292),
  (208, .union 1540 304), (206, .union 1540 386), (201, .union 1540 388), (188, .union 1540 448), (374, .union 1540 449),
  (374, .union 1540 450), (124, .union 1540 451), (649, .union 1541 386), (1444, .union 1542 449), (803, .union 1543 450),
  (1069, .union 1552 37), (80, .union 1552 161), (543, .union 1553 162), (396, .union 1553 163), (107, .union 1553 289),
  (577, .union 1554 38), (62, .union 1554 162), (407, .union 1554 163), (1221, .union 1556 290), (61, .union 1557 290),
  (61, .union 1558 290), (916, .union 1568 19), (86, .union 1568 262), (772, .union 1568 273), (753, .union 1568 274),
  (741, .union 1569 19), (86, .union 1569 261), (983, .union 1569 262), (53, .union 1569 277), (70, .union 1570 259),
  (416, .union 1570 263), (993, .union 1570 276), (53, .union 1570 278), (356, .union 1570 387), (80, .union 1571 290),
  (2199, .union 1572 19), (1256, .union 1573 19), (42, .union 1574 19), (579, .union 1574 259), (19, .union 1574 274),
  (617, .union 1574 1552), (833, .union 1584 261), (335, .union 1584 1541), (210, .union 1588 1538), (1317, .union 1592 19),
  (1345, .union 1664 19), (26, .union 1664 38), (257, .union 1664 261), (51, .union 1664 262), (451, .union 1664 263),
  (304, .union 1664 1543), (949, .union 1665 21), (143, .union 1665 38), (480, .union 1665 262), (334, .union 1665 289),
  (949, .union 1666 22), (3, .union 1666 35), (759, .union 1666 39), (195, .union 1666 290), (484, .union 1667 19),
  (413, .union 1667 289), (2081, .union 1668 19), (1076, .union 1669 19), (35, .union 1669 1538), (539, .union 1670 19),
  (573, .union 1670 259), (481, .union 1680 35), (568, .union 1680 1542), (1046, .union 1698 19), (162, .union 1700 1569),
  (137, .union 1700 1570), (962, .union 1700 1571), (840, .union 1792 52), (697, .union 1792 145), (157, .union 1792 1596),
  (65, .union 1792 1684), (717, .union 1792 1696), (1075, .union 1793 19), (122, .union 1793 180), (38, .union 1793 188),
  (723, .union 1793 482), (696, .union 1794 148), (216, .union 1794 482), (1046, .union 1794 1697), (677, .union 1795 19),
  (285, .union 1795 1696), (2134, .union 1796 19), (298, .union 1797 19), (878, .union 1797 1696), (1176, .union 1798 19),
  (1093, .union 1808 1541), (9, .union 1808 1696), (130, .union 1812 1537), (1962, .union 1824 19), (119, .union 1824 54),
  (762, .union 1825 19), (349, .union 1825 135), (972, .union 1826 19), (139, .union 1826 1696), (2051, .union 1828 19),
  (65, .union 1840 1542), (1962, .union 1920 19), (966, .union 1921 19), (966, .union 1922 19), (1381, .union 1924 19),
  (1832, .union 1952 19), (2287, .union 1984 19), (1051, .union 1985 19), (1142, .union 1986 19), (1492, .union 1988 19),
  (11000, .known 2047), (7479, .known 2046), (7479, .known 2045), (7887, .known 2043), (10000, .known 2039),
  (10000, .known 1983), (67054, .fixed 19 true)]

def fiveTree34Node6 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix6 :=
  .leaf fiveTree34Combo6 (lpPass_from_binaryGeneric fiveTree34Shape (shapeKnown 11 fiveTree34Shape) fiveTree34Fix6
    fiveTree34Combo6 fiveTree34Slots fiveTree34Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree34Node6

end UnionClosedBoundary.FiniteMask
