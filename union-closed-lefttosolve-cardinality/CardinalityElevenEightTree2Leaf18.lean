import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree2Combo18 : ShapeLPCombo 11 := [
  (29, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (39, .score 8), (8, .score 9), (130, .union 385 15),
  (130, .union 385 23), (130, .union 385 27), (130, .union 385 29), (354, .union 385 30), (103, .union 385 31),
  (130, .union 385 39), (130, .union 385 43), (130, .union 385 45), (354, .union 385 46), (103, .union 385 47),
  (130, .union 385 51), (130, .union 385 53), (354, .union 385 54), (103, .union 385 55), (130, .union 385 57),
  (354, .union 385 58), (103, .union 385 59), (354, .union 385 60), (103, .union 385 61), (377, .union 385 62),
  (59, .union 385 63), (130, .union 385 71), (130, .union 385 75), (130, .union 385 77), (354, .union 385 78),
  (103, .union 385 79), (130, .union 385 83), (130, .union 385 85), (354, .union 385 86), (103, .union 385 87),
  (130, .union 385 89), (354, .union 385 90), (103, .union 385 91), (354, .union 385 92), (103, .union 385 93),
  (377, .union 385 94), (59, .union 385 95), (130, .union 385 99), (130, .union 385 101), (354, .union 385 102),
  (103, .union 385 103), (130, .union 385 105), (354, .union 385 106), (103, .union 385 107), (354, .union 385 108),
  (103, .union 385 109), (377, .union 385 110), (59, .union 385 111), (130, .union 385 113), (354, .union 385 114),
  (103, .union 385 115), (354, .union 385 116), (103, .union 385 117), (377, .union 385 118), (59, .union 385 119),
  (354, .union 385 120), (103, .union 385 121), (377, .union 385 122), (59, .union 385 123), (377, .union 385 124),
  (59, .union 385 125), (383, .union 385 126), (43, .union 385 294), (43, .union 385 298), (43, .union 385 300),
  (43, .union 385 306), (43, .union 385 308), (43, .union 385 312), (43, .union 385 326), (43, .union 385 330),
  (43, .union 385 332), (43, .union 385 338), (43, .union 385 340), (43, .union 385 344), (43, .union 385 354),
  (43, .union 385 356), (43, .union 385 360), (43, .union 385 368), (80, .union 390 385), (80, .union 394 385),
  (80, .union 396 385), (42, .union 398 385), (80, .union 402 385), (80, .union 404 385), (42, .union 406 385),
  (80, .union 408 385), (42, .union 410 385), (42, .union 412 385), (80, .union 418 385), (80, .union 420 385),
  (80, .union 424 385), (80, .union 432 385), (42, .union 434 385), (80, .union 450 385), (80, .union 452 385),
  (42, .union 454 385), (80, .union 456 385), (163, .union 458 385), (80, .union 464 385), (42, .union 466 385),
  (80, .union 480 385), (140, .union 1537 385), (297, .union 1538 385), (12, .union 1538 400), (39, .union 1539 385),
  (14, .union 1539 482), (290, .union 1540 385), (12, .union 1540 386), (12, .union 1540 416), (46, .union 1541 385),
  (354, .union 1542 385), (103, .union 1543 385), (315, .union 1544 385), (354, .union 1546 385), (103, .union 1547 385),
  (354, .union 1548 385), (103, .union 1549 385), (377, .union 1550 385), (59, .union 1551 385), (303, .union 1552 385),
  (12, .union 1552 392), (12, .union 1553 385), (42, .union 1553 496), (354, .union 1554 385), (103, .union 1555 385),
  (354, .union 1556 385), (103, .union 1557 385), (377, .union 1558 385), (59, .union 1559 385), (354, .union 1560 385),
  (103, .union 1561 385), (377, .union 1562 385), (59, .union 1563 385), (377, .union 1564 385), (59, .union 1565 385),
  (383, .union 1566 385), (315, .union 1568 385), (354, .union 1570 385), (103, .union 1571 385), (354, .union 1572 385),
  (103, .union 1573 385), (377, .union 1574 385), (59, .union 1575 385), (354, .union 1576 385), (103, .union 1577 385),
  (377, .union 1578 385), (59, .union 1579 385), (377, .union 1580 385), (59, .union 1581 385), (383, .union 1582 385),
  (354, .union 1584 385), (103, .union 1585 385), (377, .union 1586 385), (59, .union 1587 385), (377, .union 1588 385),
  (59, .union 1589 385), (383, .union 1590 385), (377, .union 1592 385), (59, .union 1593 385), (383, .union 1594 385),
  (383, .union 1596 385), (33, .union 1598 284), (67, .union 1598 400), (42, .union 1598 422), (42, .union 1598 440),
  (76, .union 1598 1539), (300, .union 1600 385), (12, .union 1600 400), (30, .union 1601 1598), (354, .union 1602 385),
  (103, .union 1603 385), (354, .union 1604 385), (103, .union 1605 385), (377, .union 1606 385), (59, .union 1607 385),
  (354, .union 1608 385), (103, .union 1609 385), (377, .union 1610 385), (59, .union 1611 385), (377, .union 1612 385),
  (216, .union 1613 385), (383, .union 1614 385), (354, .union 1616 385), (103, .union 1617 385), (377, .union 1618 385),
  (59, .union 1619 385), (377, .union 1620 385), (59, .union 1621 385), (383, .union 1622 385), (377, .union 1624 385),
  (59, .union 1625 385), (383, .union 1626 385), (383, .union 1628 385), (39, .union 1630 278), (42, .union 1630 468),
  (76, .union 1630 1541), (130, .union 1630 1569), (354, .union 1632 385), (103, .union 1633 385), (377, .union 1634 385),
  (59, .union 1635 385), (377, .union 1636 385), (59, .union 1637 385), (383, .union 1638 385), (377, .union 1640 385),
  (59, .union 1641 385), (383, .union 1642 385), (383, .union 1644 385), (11, .union 1646 284), (90, .union 1646 392),
  (42, .union 1646 484), (42, .union 1646 488), (54, .union 1646 1545), (22, .union 1646 1601), (377, .union 1648 385),
  (59, .union 1649 385), (383, .union 1650 385), (383, .union 1652 385), (24, .union 1654 270), (83, .union 1654 386),
  (102, .union 1654 388), (87, .union 1654 416), (76, .union 1654 1601), (383, .union 1656 385), (43, .union 1658 282),
  (2, .union 1658 416), (42, .union 1658 426), (90, .union 1658 448), (28, .union 1658 482), (8, .union 1658 1541),
  (76, .union 1658 1545), (42, .union 1660 428), (42, .union 1660 436), (42, .union 1660 460), (42, .union 1660 472),
  (76, .union 1660 1553), (2, .union 1792 1601), (9, .union 1792 1630), (62, .union 1792 1646), (43, .union 1794 1660),
  (43, .union 1796 1658), (43, .union 1800 1598), (2, .union 1808 1654), (42, .union 1808 1658), (3, .union 1824 1600),
  (41, .union 1824 1630), (6, .union 1856 386), (37, .union 1856 1630), (19, .union 1920 270), (4, .union 1920 278),
  (57, .union 1920 1660), (42, .union 1922 1646), (12, .union 1924 448), (30, .union 1924 1660), (21, .union 1928 385),
  (21, .union 1928 1598), (22, .union 1936 385), (20, .union 1936 1598), (21, .union 1952 385), (10, .union 1952 400),
  (10, .union 1952 1646), (36, .union 1984 385), (6, .union 1984 1538), (1100, .known 2047), (391, .known 2046),
  (915, .known 2045), (915, .known 2043), (915, .known 2039), (915, .known 2031), (915, .known 2015),
  (915, .known 1983), (1000, .known 1919), (140, .fixed 7 false), (140, .fixed 11 false), (140, .fixed 13 false),
  (315, .fixed 14 false), (140, .fixed 19 false), (140, .fixed 21 false), (315, .fixed 22 false), (140, .fixed 25 false),
  (315, .fixed 26 false), (315, .fixed 28 false), (140, .fixed 35 false), (140, .fixed 37 false), (315, .fixed 38 false),
  (140, .fixed 41 false), (315, .fixed 42 false), (315, .fixed 44 false), (140, .fixed 49 false), (315, .fixed 50 false),
  (315, .fixed 52 false), (315, .fixed 56 false), (140, .fixed 67 false), (140, .fixed 69 false), (315, .fixed 70 false),
  (140, .fixed 73 false), (315, .fixed 74 false), (315, .fixed 76 false), (140, .fixed 81 false), (315, .fixed 82 false),
  (315, .fixed 84 false), (315, .fixed 88 false), (140, .fixed 97 false), (315, .fixed 98 false), (315, .fixed 100 false),
  (315, .fixed 104 false), (315, .fixed 112 false), (73, .fixed 262 false), (73, .fixed 266 false), (73, .fixed 268 false),
  (73, .fixed 274 false), (73, .fixed 276 false), (73, .fixed 280 false), (73, .fixed 290 false), (73, .fixed 292 false),
  (73, .fixed 296 false), (73, .fixed 304 false), (73, .fixed 322 false), (73, .fixed 324 false), (73, .fixed 328 false),
  (73, .fixed 336 false), (73, .fixed 352 false), (38505, .fixed 385 true)]

def eightTree2Node18 : ShapeUnsat 11 eightTree2Shape eightTree2Fix18 :=
  .leaf eightTree2Combo18 (lpPass_from_elevenFast eightTree2Shape (shapeKnown 11 eightTree2Shape) eightTree2Fix18
    eightTree2Combo18 eightTree2Slots eightTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree2Node18

end UnionClosedBoundary.FiniteMask
