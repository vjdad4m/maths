import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo7 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (13, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (6, .score 6), (20, .score 7), (14, .score 9), (16, .union 79 47),
  (74, .union 89 23), (16, .union 89 55), (42, .union 89 62), (80, .union 387 105), (80, .union 389 108),
  (16, .union 391 31), (205, .union 391 57), (39, .union 391 59), (205, .union 391 60), (80, .union 391 71),
  (5, .union 391 89), (92, .union 391 91), (91, .union 391 93), (92, .union 391 94), (16, .union 391 103),
  (205, .union 391 106), (76, .union 391 107), (39, .union 391 109), (205, .union 391 113), (205, .union 391 114),
  (39, .union 391 115), (244, .union 391 120), (80, .union 391 121), (114, .union 391 122), (163, .union 391 124),
  (84, .union 393 391), (50, .union 394 116), (16, .union 395 391), (78, .union 396 58), (65, .union 396 391),
  (16, .union 398 58), (68, .union 401 108), (16, .union 401 125), (58, .union 401 391), (16, .union 403 391),
  (59, .union 404 391), (16, .union 405 391), (16, .union 406 391), (205, .union 408 391), (73, .union 409 391),
  (3, .union 410 110), (143, .union 417 391), (6, .union 418 391), (74, .union 418 404), (16, .union 419 391),
  (28, .union 420 89), (57, .union 420 105), (59, .union 420 393), (16, .union 421 397), (17, .union 424 107),
  (188, .union 424 391), (18, .union 425 391), (62, .union 425 418), (55, .union 426 122), (12, .union 426 425),
  (88, .union 428 391), (180, .union 432 391), (92, .union 433 391), (22, .union 434 391), (4, .union 434 428),
  (92, .union 436 58), (16, .union 451 391), (53, .union 452 391), (16, .union 453 391), (205, .union 456 391),
  (89, .union 457 391), (16, .union 458 444), (71, .union 458 449), (3, .union 458 457), (37, .union 460 434),
  (202, .union 464 391), (3, .union 464 426), (92, .union 466 412), (92, .union 468 391), (169, .union 472 391),
  (205, .union 480 391), (92, .union 481 394), (59, .union 482 390), (18, .union 482 440), (16, .union 482 454),
  (73, .union 484 391), (54, .union 488 109), (115, .union 488 391), (16, .union 489 441), (15, .union 490 391),
  (1, .union 490 449), (16, .union 492 432), (92, .union 496 61), (28, .union 496 118), (53, .union 504 108),
  (7, .union 504 117), (30, .union 504 391), (16, .union 504 476), (98, .union 1539 391), (19, .union 1541 58),
  (194, .union 1545 391), (161, .union 1546 391), (46, .union 1547 90), (41, .union 1548 89), (116, .union 1548 391),
  (3, .union 1549 440), (34, .union 1550 39), (137, .union 1553 391), (69, .union 1554 105), (16, .union 1554 422),
  (16, .union 1554 442), (19, .union 1554 484), (49, .union 1554 496), (55, .union 1555 116), (24, .union 1555 120),
  (194, .union 1556 391), (79, .union 1558 391), (257, .union 1560 391), (155, .union 1561 391), (96, .union 1562 391),
  (147, .union 1564 391), (194, .union 1569 391), (118, .union 1570 391), (76, .union 1570 1549), (69, .union 1571 90),
  (9, .union 1571 1542), (159, .union 1572 391), (33, .union 1572 1539), (2, .union 1572 1543), (46, .union 1573 39),
  (33, .union 1573 1546), (6, .union 1574 23), (257, .union 1576 391), (155, .union 1577 391), (88, .union 1578 391),
  (155, .union 1580 391), (257, .union 1584 391), (109, .union 1585 391), (134, .union 1586 391), (21, .union 1586 1541),
  (155, .union 1588 391), (90, .union 1592 110), (21, .union 1592 390), (42, .union 1592 452), (46, .union 1592 465),
  (33, .union 1592 1547), (16, .union 1593 87), (70, .union 1593 410), (19, .union 1594 410), (1, .union 1596 93),
  (85, .union 1596 117), (4, .union 1596 452), (51, .union 1601 62), (53, .union 1601 115), (90, .union 1601 1542),
  (194, .union 1602 391), (21, .union 1603 391), (37, .union 1603 1548), (21, .union 1603 1574), (16, .union 1604 126),
  (178, .union 1604 391), (56, .union 1605 116), (79, .union 1606 391), (235, .union 1608 391), (22, .union 1608 426),
  (155, .union 1609 391), (155, .union 1610 391), (110, .union 1612 391), (257, .union 1616 391), (155, .union 1617 391),
  (6, .union 1618 124), (127, .union 1618 391), (23, .union 1618 1605), (52, .union 1620 391), (67, .union 1620 1578),
  (19, .union 1624 409), (70, .union 1624 449), (44, .union 1624 1550), (52, .union 1624 1574), (32, .union 1625 440),
  (59, .union 1625 1562), (4, .union 1626 108), (16, .union 1626 474), (257, .union 1632 391), (92, .union 1633 391),
  (8, .union 1633 1564), (155, .union 1634 391), (151, .union 1636 391), (4, .union 1636 1593), (80, .union 1640 15),
  (9, .union 1640 432), (143, .union 1640 450), (90, .union 1641 1628), (57, .union 1642 1553), (33, .union 1642 1557),
  (90, .union 1644 440), (143, .union 1648 402), (43, .union 1648 452), (16, .union 1648 473), (16, .union 1648 500),
  (45, .union 1649 1557), (45, .union 1649 1612), (16, .union 1650 123), (29, .union 1650 434), (46, .union 1650 1585),
  (55, .union 1656 460), (16, .union 1656 497), (16, .union 1656 498), (104, .union 1920 391), (90, .union 1920 1541),
  (79, .union 1921 391), (53, .union 1922 59), (26, .union 1922 440), (33, .union 1924 391), (46, .union 1924 1624),
  (71, .union 1928 1594), (71, .union 1928 1626), (13, .union 1928 1648), (61, .union 1936 391), (94, .union 1936 1656),
  (44, .union 1944 116), (46, .union 1944 465), (155, .union 1952 92), (90, .union 1960 90), (36, .union 1968 1620),
  (54, .union 1968 1633), (65, .union 1984 118), (90, .union 1984 1652), (50, .union 1992 92), (9, .union 1992 404),
  (32, .union 1992 1542), (65, .union 2000 391), (26, .union 2000 1554), (89, .union 2016 121), (2, .union 2016 458),
  (1100, .known 2047), (718, .known 2046), (718, .known 2045), (718, .known 2043), (865, .known 2039),
  (865, .known 2031), (865, .known 2015), (865, .known 1983), (118, .fixed 7 false), (167, .fixed 11 false),
  (167, .fixed 13 false), (167, .fixed 14 false), (167, .fixed 19 false), (167, .fixed 21 false), (167, .fixed 22 false),
  (216, .fixed 25 false), (216, .fixed 26 false), (216, .fixed 28 false), (167, .fixed 35 false), (167, .fixed 37 false),
  (167, .fixed 38 false), (216, .fixed 41 false), (216, .fixed 42 false), (216, .fixed 44 false), (216, .fixed 49 false),
  (216, .fixed 50 false), (216, .fixed 52 false), (265, .fixed 56 false), (167, .fixed 67 false), (167, .fixed 69 false),
  (167, .fixed 70 false), (216, .fixed 73 false), (216, .fixed 74 false), (216, .fixed 76 false), (216, .fixed 81 false),
  (216, .fixed 82 false), (216, .fixed 84 false), (265, .fixed 88 false), (216, .fixed 97 false), (216, .fixed 98 false),
  (216, .fixed 100 false), (265, .fixed 104 false), (265, .fixed 112 false), (167, .fixed 385 false), (167, .fixed 386 false),
  (167, .fixed 388 false), (216, .fixed 392 false), (216, .fixed 400 false), (216, .fixed 416 false), (216, .fixed 448 false),
  (207, .fixed 1537 false), (207, .fixed 1538 false), (207, .fixed 1540 false), (256, .fixed 1544 false), (256, .fixed 1552 false),
  (256, .fixed 1568 false), (256, .fixed 1600 false), (11047, .fixed 391 true), (143, .fixed 27 false), (143, .fixed 29 false),
  (143, .fixed 30 false), (143, .fixed 43 false), (143, .fixed 45 false), (143, .fixed 46 false), (143, .fixed 51 false),
  (143, .fixed 53 false), (143, .fixed 54 false), (143, .fixed 75 false), (143, .fixed 77 false), (143, .fixed 78 false),
  (143, .fixed 83 false), (143, .fixed 85 false), (143, .fixed 86 false), (143, .fixed 99 false), (143, .fixed 101 false),
  (143, .fixed 102 false)]

def sevenTree0Node7 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix7 :=
  .leaf sevenTree0Combo7 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix7
    sevenTree0Combo7 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node7

end UnionClosedBoundary.FiniteMask
