import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo9 : ShapeLPCombo 11 := [
  (203, .score 0), (65, .score 1), (65, .score 2), (65, .score 3), (65, .score 4),
  (65, .score 5), (77, .score 6), (268, .score 7), (129, .score 9), (1428, .union 385 15),
  (1428, .union 385 23), (1428, .union 385 27), (1615, .union 385 29), (2014, .union 385 30), (923, .union 385 31),
  (1428, .union 385 39), (1428, .union 385 43), (1428, .union 385 45), (2072, .union 385 46), (865, .union 385 47),
  (1428, .union 385 51), (1428, .union 385 53), (2014, .union 385 54), (923, .union 385 55), (1428, .union 385 57),
  (2014, .union 385 58), (923, .union 385 59), (2673, .union 385 60), (264, .union 385 61), (2445, .union 385 62),
  (160, .union 385 63), (1317, .union 385 71), (1317, .union 385 75), (1317, .union 385 77), (2562, .union 385 78),
  (559, .union 385 79), (1010, .union 385 83), (1010, .union 385 85), (2334, .union 385 86), (788, .union 385 87),
  (1010, .union 385 89), (2334, .union 385 90), (788, .union 385 91), (2334, .union 385 92), (788, .union 385 93),
  (2310, .union 385 94), (1315, .union 385 99), (1010, .union 385 101), (2334, .union 385 102), (788, .union 385 103),
  (1010, .union 385 105), (2562, .union 385 106), (559, .union 385 107), (2562, .union 385 108), (559, .union 385 109),
  (2310, .union 385 110), (1317, .union 385 113), (2562, .union 385 114), (559, .union 385 115), (2334, .union 385 116),
  (788, .union 385 117), (2310, .union 385 118), (2562, .union 385 120), (559, .union 385 121), (2310, .union 385 122),
  (2310, .union 385 124), (79, .union 386 61), (229, .union 386 121), (302, .union 388 58), (361, .union 396 54),
  (229, .union 396 116), (229, .union 400 107), (229, .union 400 109), (307, .union 404 105), (28, .union 406 387),
  (183, .union 406 401), (3, .union 408 99), (23, .union 408 389), (69, .union 412 101), (229, .union 416 86),
  (229, .union 416 90), (183, .union 417 404), (183, .union 428 393), (58, .union 432 47), (172, .union 458 58),
  (155, .union 458 387), (5, .union 458 432), (456, .union 458 440), (46, .union 460 30), (742, .union 460 418),
  (394, .union 464 398), (788, .union 466 385), (788, .union 468 385), (788, .union 472 385), (185, .union 480 58),
  (420, .union 480 61), (712, .union 480 406), (484, .union 482 385), (304, .union 482 396), (788, .union 484 385),
  (788, .union 488 385), (481, .union 496 385), (307, .union 496 396), (390, .union 1537 30), (467, .union 1537 440),
  (817, .union 1537 448), (307, .union 1538 85), (862, .union 1538 408), (550, .union 1538 412), (923, .union 1538 436),
  (414, .union 1539 46), (918, .union 1539 404), (96, .union 1539 420), (516, .union 1540 402), (540, .union 1540 408),
  (923, .union 1540 410), (392, .union 1540 432), (271, .union 1540 450), (1317, .union 1541 424), (111, .union 1541 432),
  (2673, .union 1542 385), (264, .union 1543 385), (659, .union 1543 416), (307, .union 1544 83), (229, .union 1544 92),
  (20, .union 1544 404), (520, .union 1544 420), (862, .union 1544 432), (220, .union 1544 434), (448, .union 1544 454),
  (742, .union 1545 402), (686, .union 1545 418), (2201, .union 1546 385), (736, .union 1547 385), (187, .union 1547 416),
  (2673, .union 1548 385), (105, .union 1549 385), (447, .union 1549 386), (371, .union 1549 416), (2445, .union 1550 385),
  (229, .union 1552 79), (470, .union 1552 420), (686, .union 1552 428), (211, .union 1552 434), (1047, .union 1552 450),
  (111, .union 1553 424), (1317, .union 1553 456), (2673, .union 1554 385), (264, .union 1555 385), (659, .union 1555 392),
  (2673, .union 1556 385), (187, .union 1557 46), (264, .union 1557 385), (472, .union 1557 1546), (2445, .union 1558 385),
  (2673, .union 1560 385), (216, .union 1561 385), (707, .union 1561 448), (2445, .union 1562 385), (2445, .union 1564 385),
  (1958, .union 1566 385), (297, .union 1568 54), (307, .union 1568 89), (492, .union 1568 434), (1047, .union 1568 452),
  (340, .union 1568 454), (169, .union 1569 402), (2673, .union 1570 385), (923, .union 1571 385), (2673, .union 1572 385),
  (264, .union 1573 385), (457, .union 1573 386), (202, .union 1573 392), (2445, .union 1574 385), (2673, .union 1576 385),
  (923, .union 1577 385), (2445, .union 1578 385), (2445, .union 1580 385), (2673, .union 1584 385), (109, .union 1585 385),
  (814, .union 1585 392), (2445, .union 1586 385), (2445, .union 1588 385), (2255, .union 1590 385), (2445, .union 1592 385),
  (1958, .union 1594 385), (1958, .union 1596 385), (229, .union 1600 115), (304, .union 1600 412), (923, .union 1600 422),
  (923, .union 1600 426), (54, .union 1600 428), (1317, .union 1601 390), (2562, .union 1602 385), (559, .union 1603 385),
  (229, .union 1603 400), (2562, .union 1604 385), (788, .union 1605 385), (2310, .union 1606 385), (2562, .union 1608 385),
  (559, .union 1609 385), (229, .union 1609 388), (2310, .union 1610 385), (2310, .union 1612 385), (1798, .union 1614 385),
  (2562, .union 1616 385), (559, .union 1617 385), (229, .union 1617 386), (2310, .union 1618 385), (2310, .union 1620 385),
  (1798, .union 1622 385), (2310, .union 1624 385), (1798, .union 1626 385), (2027, .union 1628 385), (2562, .union 1632 385),
  (559, .union 1633 385), (229, .union 1633 388), (2310, .union 1634 385), (2310, .union 1636 385), (2310, .union 1640 385),
  (1798, .union 1642 385), (1798, .union 1644 385), (2310, .union 1648 385), (1798, .union 1650 385), (1798, .union 1652 385),
  (1798, .union 1656 385), (169, .union 1920 400), (1259, .union 1920 1569), (229, .union 1922 102), (226, .union 1922 396),
  (468, .union 1922 398), (923, .union 1924 464), (160, .union 1926 400), (238, .union 1928 101), (72, .union 1928 390),
  (342, .union 1928 420), (271, .union 1928 452), (96, .union 1930 388), (64, .union 1930 448), (160, .union 1932 385),
  (1639, .union 1936 385), (160, .union 1938 1568), (36, .union 1940 1544), (123, .union 1940 1600), (49, .union 1944 385),
  (38, .union 1944 390), (72, .union 1944 449), (862, .union 1952 394), (61, .union 1952 398), (160, .union 1954 388),
  (659, .union 1955 388), (160, .union 1956 61), (160, .union 1960 389), (659, .union 1961 400), (160, .union 1968 385),
  (5, .union 1969 386), (222, .union 1984 30), (566, .union 1984 394), (229, .union 1989 386), (11000, .known 2047),
  (5738, .known 2046), (8643, .known 2045), (8643, .known 2043), (8643, .known 2039), (8643, .known 2031),
  (8643, .known 2015), (8385, .known 1983), (1674, .fixed 7 false), (1674, .fixed 11 false), (1674, .fixed 13 false),
  (2643, .fixed 14 false), (1674, .fixed 19 false), (1674, .fixed 21 false), (2643, .fixed 22 false), (1674, .fixed 25 false),
  (2643, .fixed 26 false), (2643, .fixed 28 false), (1674, .fixed 35 false), (1674, .fixed 37 false), (2643, .fixed 38 false),
  (1674, .fixed 41 false), (2643, .fixed 42 false), (2643, .fixed 44 false), (1674, .fixed 49 false), (2643, .fixed 50 false),
  (2643, .fixed 52 false), (2643, .fixed 56 false), (1588, .fixed 67 false), (1588, .fixed 69 false), (2557, .fixed 70 false),
  (1588, .fixed 73 false), (2557, .fixed 74 false), (2557, .fixed 76 false), (1588, .fixed 81 false), (2557, .fixed 82 false),
  (2557, .fixed 84 false), (2557, .fixed 88 false), (1588, .fixed 97 false), (2557, .fixed 98 false), (2557, .fixed 100 false),
  (2557, .fixed 104 false), (2557, .fixed 112 false), (210612, .fixed 385 true)]

def sevenTree0Node9 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix9 :=
  .leaf sevenTree0Combo9 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix9
    sevenTree0Combo9 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node9

end UnionClosedBoundary.FiniteMask
