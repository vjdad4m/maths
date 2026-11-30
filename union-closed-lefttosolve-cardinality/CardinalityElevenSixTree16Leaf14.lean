import CardinalityElevenSixTree16Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree16Combo14 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (8, .score 2), (8, .score 3), (15, .score 5),
  (23, .score 7), (9, .score 8), (8, .score 9), (5, .union 45 7), (40, .union 53 11),
  (36, .union 58 7), (52, .union 131 13), (74, .union 131 35), (140, .union 131 37), (84, .union 131 38),
  (103, .union 131 41), (110, .union 131 42), (13, .union 131 43), (189, .union 131 44), (90, .union 131 45),
  (96, .union 131 46), (141, .union 131 49), (243, .union 131 52), (2, .union 131 53), (29, .union 131 55),
  (235, .union 131 56), (14, .union 131 57), (27, .union 131 59), (228, .union 131 60), (106, .union 131 61),
  (106, .union 131 62), (19, .union 134 38), (18, .union 137 41), (64, .union 137 57), (18, .union 138 42),
  (64, .union 138 50), (94, .union 140 131), (22, .union 142 58), (32, .union 161 131), (32, .union 162 14),
  (1, .union 164 134), (81, .union 168 14), (62, .union 176 134), (27, .union 178 14), (131, .union 259 131),
  (36, .union 261 38), (33, .union 261 39), (54, .union 262 50), (128, .union 262 131), (31, .union 263 131),
  (68, .union 265 131), (44, .union 265 133), (93, .union 266 131), (31, .union 266 140), (230, .union 268 131),
  (75, .union 269 54), (67, .union 269 131), (7, .union 269 140), (130, .union 289 131), (36, .union 290 131),
  (38, .union 290 265), (181, .union 292 131), (85, .union 293 131), (85, .union 294 131), (179, .union 296 131),
  (84, .union 297 131), (84, .union 298 131), (148, .union 300 131), (234, .union 304 131), (58, .union 305 131),
  (218, .union 308 131), (93, .union 309 131), (147, .union 310 131), (216, .union 312 131), (91, .union 313 131),
  (91, .union 314 131), (170, .union 316 131), (31, .union 385 13), (51, .union 388 14), (72, .union 416 131),
  (4, .union 432 270), (34, .union 448 131), (64, .union 449 131), (64, .union 450 15), (144, .union 452 131),
  (3, .union 453 131), (3, .union 454 131), (143, .union 456 131), (55, .union 457 131), (1, .union 458 131),
  (80, .union 460 131), (79, .union 480 131), (85, .union 496 131), (70, .union 1537 176), (91, .union 1537 180),
  (7, .union 1537 263), (44, .union 1537 290), (1, .union 1538 290), (57, .union 1538 305), (47, .union 1538 388),
  (117, .union 1538 392), (16, .union 1538 450), (28, .union 1539 184), (39, .union 1539 305), (23, .union 1539 451),
  (149, .union 1540 131), (36, .union 1540 385), (67, .union 1540 386), (153, .union 1541 306), (70, .union 1541 432),
  (82, .union 1542 51), (4, .union 1542 176), (43, .union 1542 184), (8, .union 1542 290), (10, .union 1542 394),
  (75, .union 1542 396), (77, .union 1543 131), (257, .union 1544 131), (18, .union 1544 388), (12, .union 1544 390),
  (38, .union 1545 133), (18, .union 1545 184), (12, .union 1545 389), (32, .union 1546 49), (4, .union 1546 432),
  (143, .union 1546 448), (281, .union 1548 131), (5, .union 1548 392), (55, .union 1549 50), (54, .union 1550 131),
  (3, .union 1550 290), (8, .union 1551 131), (237, .union 1568 131), (48, .union 1569 131), (48, .union 1569 263),
  (79, .union 1570 387), (61, .union 1570 1549), (222, .union 1572 131), (99, .union 1573 131), (99, .union 1574 131),
  (221, .union 1576 131), (97, .union 1577 131), (97, .union 1578 131), (175, .union 1580 131), (190, .union 1584 131),
  (23, .union 1584 1543), (75, .union 1584 1547), (85, .union 1585 267), (60, .union 1585 270), (147, .union 1586 131),
  (35, .union 1586 1540), (261, .union 1588 131), (108, .union 1589 131), (143, .union 1590 131), (259, .union 1592 131),
  (105, .union 1593 131), (105, .union 1594 131), (198, .union 1596 131), (11, .union 1664 265), (70, .union 1664 1539),
  (99, .union 1664 1550), (61, .union 1665 1549), (24, .union 1665 1585), (85, .union 1666 270), (124, .union 1668 53),
  (13, .union 1668 1585), (9, .union 1669 265), (9, .union 1670 266), (5, .union 1671 51), (21, .union 1671 58),
  (10, .union 1671 1569), (2, .union 1672 1584), (7, .union 1673 261), (7, .union 1674 41), (52, .union 1675 54),
  (12, .union 1675 261), (86, .union 1676 57), (32, .union 1696 11), (9, .union 1696 271), (43, .union 1696 1546),
  (8, .union 1700 131), (68, .union 1712 1545), (23, .union 1712 1547), (106, .union 1792 13), (15, .union 1792 35),
  (11, .union 1792 41), (11, .union 1792 42), (18, .union 1792 43), (6, .union 1792 56), (80, .union 1792 164),
  (14, .union 1792 307), (16, .union 1792 449), (9, .union 1793 11), (33, .union 1793 15), (84, .union 1793 58),
  (79, .union 1793 131), (6, .union 1793 385), (14, .union 1794 51), (168, .union 1794 131), (6, .union 1794 386),
  (38, .union 1795 54), (2, .union 1795 131), (27, .union 1795 177), (19, .union 1795 1570), (276, .union 1796 131),
  (145, .union 1797 1672), (85, .union 1798 131), (21, .union 1798 172), (52, .union 1798 1569), (6, .union 1798 1587),
  (20, .union 1800 50), (254, .union 1800 131), (20, .union 1801 49), (109, .union 1801 131), (22, .union 1801 141),
  (10, .union 1801 393), (99, .union 1802 7), (15, .union 1802 188), (8, .union 1802 388), (20, .union 1802 1571),
  (9, .union 1802 1587), (11, .union 1802 1668), (241, .union 1804 131), (190, .union 1805 131), (84, .union 1806 131),
  (210, .union 1824 131), (59, .union 1825 11), (1, .union 1825 1542), (24, .union 1825 1794), (85, .union 1826 131),
  (163, .union 1828 131), (161, .union 1832 131), (246, .union 1840 131), (183, .union 1844 131), (187, .union 1848 131),
  (51, .union 1920 261), (85, .union 1920 1545), (21, .union 1923 291), (21, .union 1923 1550), (47, .union 1924 266),
  (26, .union 1924 1537), (42, .union 1928 261), (10, .union 1928 265), (19, .union 1928 1797), (156, .union 1984 131),
  (77, .union 1988 131), (75, .union 1992 131), (1100, .known 2047), (691, .known 2046), (691, .known 2045),
  (841, .known 2043), (837, .known 2039), (1000, .known 2031), (1000, .known 1983), (12690, .fixed 131 true)]

def sixTree16Node14 : ShapeUnsat 11 sixTree16Shape sixTree16Fix14 :=
  .leaf sixTree16Combo14 (lpPass_from_elevenFast sixTree16Shape (shapeKnown 11 sixTree16Shape) sixTree16Fix14
    sixTree16Combo14 sixTree16Slots sixTree16Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree16Node14

end UnionClosedBoundary.FiniteMask
