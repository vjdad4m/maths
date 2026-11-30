import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree2Combo19 : ShapeLPCombo 11 := [
  (16, .score 0), (18, .score 1), (5, .score 2), (5, .score 3), (5, .score 4),
  (5, .score 5), (5, .score 6), (31, .score 8), (10, .score 9), (26, .union 107 29),
  (39, .union 110 29), (18, .union 122 29), (106, .union 259 15), (106, .union 259 23), (106, .union 259 27),
  (51, .union 259 29), (205, .union 259 30), (106, .union 259 39), (106, .union 259 43), (36, .union 259 45),
  (180, .union 259 46), (63, .union 259 47), (106, .union 259 51), (219, .union 259 53), (55, .union 259 54),
  (63, .union 259 55), (219, .union 259 57), (55, .union 259 58), (63, .union 259 59), (309, .union 259 60),
  (201, .union 259 61), (106, .union 259 71), (106, .union 259 75), (219, .union 259 77), (118, .union 259 78),
  (106, .union 259 83), (219, .union 259 85), (118, .union 259 86), (103, .union 259 89), (205, .union 259 90),
  (63, .union 259 91), (318, .union 259 92), (184, .union 259 94), (106, .union 259 99), (219, .union 259 101),
  (104, .union 259 102), (14, .union 259 103), (219, .union 259 105), (118, .union 259 106), (318, .union 259 108),
  (201, .union 259 109), (99, .union 259 110), (219, .union 259 113), (55, .union 259 114), (63, .union 259 115),
  (318, .union 259 116), (184, .union 259 118), (314, .union 259 120), (167, .union 259 122), (322, .union 259 124),
  (163, .union 259 125), (143, .union 259 126), (35, .union 261 259), (25, .union 262 259), (35, .union 265 259),
  (25, .union 266 259), (112, .union 268 259), (35, .union 273 259), (25, .union 274 259), (112, .union 276 259),
  (112, .union 280 259), (81, .union 284 259), (35, .union 289 259), (25, .union 290 259), (112, .union 292 259),
  (112, .union 296 259), (26, .union 300 46), (59, .union 300 259), (112, .union 304 259), (5, .union 308 120),
  (35, .union 321 259), (25, .union 322 259), (112, .union 324 62), (5, .union 336 117), (85, .union 340 58),
  (26, .union 344 110), (9, .union 352 60), (59, .union 356 58), (25, .union 356 62), (3, .union 368 121),
  (71, .union 385 106), (148, .union 388 259), (16, .union 389 89), (2, .union 389 259), (17, .union 390 259),
  (148, .union 392 259), (2, .union 393 259), (17, .union 394 259), (130, .union 396 259), (148, .union 400 259),
  (19, .union 401 259), (130, .union 404 259), (130, .union 408 259), (92, .union 412 259), (118, .union 416 259),
  (31, .union 417 259), (17, .union 418 259), (130, .union 420 259), (130, .union 424 259), (92, .union 428 259),
  (130, .union 432 259), (92, .union 436 259), (92, .union 440 259), (148, .union 448 259), (9, .union 449 121),
  (2, .union 449 259), (17, .union 450 259), (130, .union 452 259), (130, .union 456 259), (397, .union 460 259),
  (130, .union 464 259), (92, .union 468 259), (92, .union 472 259), (130, .union 480 259), (92, .union 484 259),
  (92, .union 488 259), (397, .union 496 259), (217, .union 1537 259), (47, .union 1538 117), (5, .union 1538 259),
  (108, .union 1538 336), (12, .union 1538 401), (29, .union 1538 416), (20, .union 1539 78), (20, .union 1539 110),
  (17, .union 1539 402), (294, .union 1540 259), (83, .union 1541 86), (18, .union 1541 93), (83, .union 1541 102),
  (35, .union 1541 347), (82, .union 1542 114), (43, .union 1542 259), (80, .union 1542 308), (63, .union 1544 79),
  (63, .union 1544 87), (37, .union 1544 107), (69, .union 1544 114), (219, .union 1545 259), (87, .union 1546 117),
  (118, .union 1546 259), (63, .union 1547 93), (291, .union 1548 259), (4, .union 1549 86), (17, .union 1549 106),
  (97, .union 1549 259), (26, .union 1550 117), (85, .union 1550 259), (274, .union 1552 259), (3, .union 1552 284),
  (17, .union 1552 352), (30, .union 1553 78), (189, .union 1553 121), (18, .union 1554 102), (37, .union 1554 319),
  (30, .union 1554 351), (83, .union 1554 1549), (63, .union 1555 259), (318, .union 1556 259), (155, .union 1557 259),
  (318, .union 1560 259), (155, .union 1561 259), (120, .union 1562 93), (322, .union 1564 259), (163, .union 1565 259),
  (143, .union 1566 259), (293, .union 1568 259), (1, .union 1568 386), (85, .union 1569 312), (85, .union 1569 332),
  (50, .union 1569 1562), (80, .union 1570 352), (59, .union 1570 386), (46, .union 1570 1557), (44, .union 1571 259),
  (19, .union 1571 1561), (318, .union 1572 259), (63, .union 1573 31), (37, .union 1573 54), (87, .union 1573 259),
  (14, .union 1573 389), (83, .union 1574 45), (68, .union 1574 259), (33, .union 1574 367), (318, .union 1576 259),
  (47, .union 1577 62), (155, .union 1577 259), (37, .union 1578 117), (148, .union 1578 1558), (322, .union 1580 259),
  (163, .union 1581 259), (143, .union 1582 259), (318, .union 1584 259), (73, .union 1585 1550), (15, .union 1585 1562),
  (155, .union 1586 259), (8, .union 1586 379), (322, .union 1588 259), (163, .union 1589 259), (143, .union 1590 259),
  (322, .union 1592 259), (163, .union 1593 259), (143, .union 1594 259), (306, .union 1596 259), (105, .union 1597 259),
  (229, .union 1598 259), (274, .union 1600 259), (20, .union 1600 449), (62, .union 1601 328), (6, .union 1601 352),
  (85, .union 1601 360), (29, .union 1601 393), (1, .union 1602 30), (83, .union 1602 1585), (63, .union 1603 259),
  (236, .union 1604 259), (82, .union 1604 368), (52, .union 1605 259), (112, .union 1605 367), (184, .union 1606 259),
  (288, .union 1608 259), (30, .union 1608 1585), (184, .union 1610 259), (322, .union 1612 259), (163, .union 1613 259),
  (143, .union 1614 259), (304, .union 1616 259), (113, .union 1617 54), (88, .union 1617 259), (83, .union 1618 89),
  (81, .union 1618 259), (20, .union 1618 1548), (322, .union 1620 259), (163, .union 1621 259), (143, .union 1622 259),
  (322, .union 1624 259), (163, .union 1625 259), (143, .union 1626 259), (306, .union 1628 259), (123, .union 1629 259),
  (102, .union 1630 259), (93, .union 1631 259), (318, .union 1632 259), (17, .union 1633 89), (155, .union 1633 259),
  (30, .union 1633 375), (15, .union 1634 45), (8, .union 1634 1548), (47, .union 1634 1609), (322, .union 1636 259),
  (163, .union 1637 259), (143, .union 1638 259), (322, .union 1640 259), (163, .union 1641 259), (143, .union 1642 259),
  (306, .union 1644 259), (105, .union 1645 259), (89, .union 1646 259), (322, .union 1648 259), (163, .union 1649 259),
  (143, .union 1650 259), (306, .union 1652 259), (105, .union 1653 259), (182, .union 1654 259), (306, .union 1656 259),
  (340, .union 1657 259), (150, .union 1658 259), (49, .union 1660 103), (50, .union 1660 328), (58, .union 1660 344),
  (49, .union 1660 1539), (63, .union 1660 1543), (112, .union 1792 1609), (85, .union 1796 29), (85, .union 1800 1602),
  (37, .union 1804 1609), (85, .union 1808 45), (37, .union 1812 1605), (37, .union 1816 1601), (7, .union 1824 58),
  (28, .union 1824 1561), (20, .union 1824 1570), (30, .union 1824 1634), (5, .union 1828 1538), (31, .union 1828 1544),
  (37, .union 1832 78), (37, .union 1840 1558), (85, .union 1856 1634), (31, .union 1860 1544), (5, .union 1860 1609),
  (37, .union 1864 1602), (37, .union 1872 1554), (22, .union 1888 1586), (15, .union 1888 1616), (130, .union 1920 259),
  (92, .union 1924 259), (92, .union 1928 259), (34, .union 1932 259), (92, .union 1936 259), (34, .union 1940 259),
  (34, .union 1944 259), (92, .union 1952 259), (34, .union 1956 259), (34, .union 1960 259), (34, .union 1968 259),
  (92, .union 1984 259), (34, .union 1988 259), (34, .union 1992 259), (34, .union 2000 259), (34, .union 2016 259),
  (1100, .known 2047), (663, .known 2046), (631, .known 2045), (894, .known 2043), (894, .known 2039),
  (894, .known 2031), (894, .known 2015), (894, .known 1983), (1000, .known 1919), (129, .fixed 7 false),
  (129, .fixed 11 false), (217, .fixed 13 false), (206, .fixed 14 false), (129, .fixed 19 false), (217, .fixed 21 false),
  (206, .fixed 22 false), (217, .fixed 25 false), (206, .fixed 26 false), (294, .fixed 28 false), (129, .fixed 35 false),
  (217, .fixed 37 false), (206, .fixed 38 false), (217, .fixed 41 false), (206, .fixed 42 false), (294, .fixed 44 false),
  (217, .fixed 49 false), (206, .fixed 50 false), (294, .fixed 52 false), (294, .fixed 56 false), (129, .fixed 67 false),
  (217, .fixed 69 false), (206, .fixed 70 false), (217, .fixed 73 false), (206, .fixed 74 false), (294, .fixed 76 false),
  (217, .fixed 81 false), (206, .fixed 82 false), (294, .fixed 84 false), (294, .fixed 88 false), (217, .fixed 97 false),
  (206, .fixed 98 false), (294, .fixed 100 false), (294, .fixed 104 false), (294, .fixed 112 false), (29411, .fixed 259 true)]

def eightTree2Node19 : ShapeUnsat 11 eightTree2Shape eightTree2Fix19 :=
  .leaf eightTree2Combo19 (lpPass_from_elevenFast eightTree2Shape (shapeKnown 11 eightTree2Shape) eightTree2Fix19
    eightTree2Combo19 eightTree2Slots eightTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree2Node19

end UnionClosedBoundary.FiniteMask
