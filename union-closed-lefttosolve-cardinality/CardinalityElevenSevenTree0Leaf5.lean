import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo5 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (8, .score 6), (15, .score 7), (15, .score 9), (20, .union 78 54),
  (19, .union 85 78), (95, .union 89 78), (81, .union 387 15), (114, .union 387 29), (127, .union 387 30),
  (146, .union 387 45), (95, .union 387 46), (146, .union 387 53), (95, .union 387 54), (95, .union 387 57),
  (146, .union 387 58), (211, .union 387 60), (79, .union 387 61), (79, .union 387 62), (81, .union 387 71),
  (81, .union 387 99), (95, .union 387 101), (146, .union 387 102), (146, .union 387 105), (95, .union 387 106),
  (211, .union 387 108), (79, .union 387 109), (79, .union 387 110), (146, .union 387 113), (95, .union 387 114),
  (211, .union 387 116), (79, .union 387 117), (79, .union 387 118), (211, .union 387 120), (79, .union 387 121),
  (79, .union 387 122), (159, .union 387 124), (157, .union 389 387), (157, .union 390 387), (157, .union 393 387),
  (157, .union 394 387), (51, .union 396 101), (51, .union 396 114), (17, .union 396 387), (157, .union 401 387),
  (157, .union 402 387), (67, .union 404 77), (98, .union 404 387), (98, .union 408 387), (157, .union 417 387),
  (157, .union 418 387), (98, .union 420 387), (98, .union 424 387), (71, .union 432 86), (25, .union 432 92),
  (98, .union 432 387), (157, .union 449 387), (157, .union 450 387), (10, .union 464 27), (51, .union 464 106),
  (98, .union 464 387), (17, .union 480 387), (72, .union 1539 408), (29, .union 1541 92), (65, .union 1541 456),
  (51, .union 1542 408), (32, .union 1545 54), (62, .union 1545 90), (44, .union 1546 92), (65, .union 1546 452),
  (81, .union 1548 39), (99, .union 1548 85), (22, .union 1548 432), (22, .union 1548 1539), (160, .union 1553 480),
  (32, .union 1554 29), (15, .union 1554 396), (23, .union 1554 456), (66, .union 1554 1541), (23, .union 1554 1545),
  (51, .union 1556 46), (8, .union 1556 57), (81, .union 1556 75), (84, .union 1556 90), (71, .union 1560 27),
  (30, .union 1560 83), (124, .union 1560 420), (94, .union 1569 92), (15, .union 1569 1542), (51, .union 1569 1546),
  (57, .union 1570 404), (43, .union 1570 1545), (75, .union 1572 86), (134, .union 1572 456), (80, .union 1576 77),
  (52, .union 1576 89), (20, .union 1576 92), (12, .union 1576 452), (51, .union 1584 83), (28, .union 1584 85),
  (145, .union 1584 452), (6, .union 1601 432), (94, .union 1601 1542), (60, .union 1601 1570), (36, .union 1602 396),
  (124, .union 1602 424), (225, .union 1604 387), (225, .union 1608 387), (81, .union 1616 23), (52, .union 1616 396),
  (47, .union 1616 464), (45, .union 1616 480), (19, .union 1632 30), (81, .union 1632 43), (81, .union 1632 51),
  (43, .union 1632 57), (79, .union 1920 94), (62, .union 1920 1576), (94, .union 1920 1628), (13, .union 1921 78),
  (79, .union 1921 93), (16, .union 1921 1572), (79, .union 1922 387), (94, .union 1922 1652), (94, .union 1922 1656),
  (188, .union 1924 387), (15, .union 1925 387), (15, .union 1926 387), (188, .union 1928 387), (15, .union 1929 387),
  (15, .union 1930 387), (109, .union 1932 387), (188, .union 1936 387), (15, .union 1937 464), (15, .union 1938 387),
  (109, .union 1940 387), (109, .union 1944 387), (188, .union 1952 387), (15, .union 1953 387), (15, .union 1954 387),
  (109, .union 1956 387), (391, .union 1960 387), (109, .union 1968 387), (188, .union 1984 387), (15, .union 1985 387),
  (15, .union 1986 387), (109, .union 1988 387), (109, .union 1992 387), (156, .union 2000 387), (109, .union 2016 387),
  (43, .union 2032 387), (1100, .known 2047), (680, .known 2046), (680, .known 2045), (832, .known 2043),
  (832, .known 2039), (832, .known 2031), (832, .known 2015), (832, .known 1983), (130, .fixed 7 false),
  (130, .fixed 11 false), (181, .fixed 13 false), (181, .fixed 14 false), (130, .fixed 19 false), (181, .fixed 21 false),
  (181, .fixed 22 false), (181, .fixed 25 false), (181, .fixed 26 false), (232, .fixed 28 false), (130, .fixed 35 false),
  (181, .fixed 37 false), (181, .fixed 38 false), (181, .fixed 41 false), (181, .fixed 42 false), (232, .fixed 44 false),
  (181, .fixed 49 false), (181, .fixed 50 false), (232, .fixed 52 false), (232, .fixed 56 false), (130, .fixed 67 false),
  (181, .fixed 69 false), (181, .fixed 70 false), (181, .fixed 73 false), (181, .fixed 74 false), (232, .fixed 76 false),
  (181, .fixed 81 false), (181, .fixed 82 false), (232, .fixed 84 false), (232, .fixed 88 false), (181, .fixed 97 false),
  (181, .fixed 98 false), (232, .fixed 100 false), (232, .fixed 104 false), (232, .fixed 112 false), (189, .fixed 385 false),
  (189, .fixed 386 false), (240, .fixed 388 false), (240, .fixed 392 false), (240, .fixed 400 false), (240, .fixed 416 false),
  (240, .fixed 448 false), (192, .fixed 1537 false), (192, .fixed 1538 false), (242, .fixed 1540 false), (242, .fixed 1544 false),
  (242, .fixed 1552 false), (242, .fixed 1568 false), (242, .fixed 1600 false), (327, .fixed 391 false), (327, .fixed 395 false),
  (92, .fixed 397 false), (92, .fixed 398 false), (327, .fixed 403 false), (92, .fixed 405 false), (92, .fixed 406 false),
  (92, .fixed 409 false), (92, .fixed 410 false), (172, .fixed 412 false), (327, .fixed 419 false), (92, .fixed 421 false),
  (92, .fixed 422 false), (92, .fixed 425 false), (92, .fixed 426 false), (172, .fixed 428 false), (92, .fixed 433 false),
  (92, .fixed 434 false), (172, .fixed 436 false), (172, .fixed 440 false), (327, .fixed 451 false), (92, .fixed 453 false),
  (92, .fixed 454 false), (92, .fixed 457 false), (92, .fixed 458 false), (172, .fixed 460 false), (92, .fixed 465 false),
  (92, .fixed 466 false), (172, .fixed 468 false), (172, .fixed 472 false), (92, .fixed 481 false), (92, .fixed 482 false),
  (172, .fixed 484 false), (172, .fixed 488 false), (172, .fixed 496 false), (17, .fixed 1543 false), (17, .fixed 1547 false),
  (96, .fixed 1549 false), (96, .fixed 1550 false), (17, .fixed 1555 false), (96, .fixed 1557 false), (96, .fixed 1558 false),
  (96, .fixed 1561 false), (96, .fixed 1562 false), (175, .fixed 1564 false), (17, .fixed 1571 false), (96, .fixed 1573 false),
  (96, .fixed 1574 false), (96, .fixed 1577 false), (96, .fixed 1578 false), (175, .fixed 1580 false), (96, .fixed 1585 false),
  (96, .fixed 1586 false), (175, .fixed 1588 false), (175, .fixed 1592 false), (17, .fixed 1603 false), (96, .fixed 1605 false),
  (96, .fixed 1606 false), (96, .fixed 1609 false), (96, .fixed 1610 false), (175, .fixed 1612 false), (96, .fixed 1617 false),
  (96, .fixed 1618 false), (175, .fixed 1620 false), (175, .fixed 1624 false), (96, .fixed 1633 false), (96, .fixed 1634 false),
  (175, .fixed 1636 false), (175, .fixed 1640 false), (175, .fixed 1648 false), (8739, .fixed 387 true)]

def sevenTree0Node5 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix5 :=
  .leaf sevenTree0Combo5 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix5
    sevenTree0Combo5 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node5

end UnionClosedBoundary.FiniteMask
