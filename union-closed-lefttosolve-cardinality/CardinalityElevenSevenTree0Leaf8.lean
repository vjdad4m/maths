import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo8 : ShapeLPCombo 11 := [
  (17, .score 0), (17, .score 1), (12, .score 2), (8, .score 3), (8, .score 4),
  (4, .score 5), (4, .score 6), (17, .score 7), (13, .score 9), (82, .union 30 27),
  (37, .union 45 27), (33, .union 54 53), (59, .union 61 27), (60, .union 62 27), (57, .union 71 27),
  (99, .union 78 27), (46, .union 83 43), (6, .union 86 83), (27, .union 86 85), (12, .union 125 27),
  (12, .union 126 27), (76, .union 390 58), (16, .union 391 15), (392, .union 391 27), (132, .union 391 46),
  (18, .union 391 51), (99, .union 391 53), (84, .union 391 54), (167, .union 391 57), (10, .union 391 59),
  (208, .union 391 60), (92, .union 391 75), (132, .union 391 77), (24, .union 391 78), (86, .union 391 89),
  (167, .union 391 90), (10, .union 391 91), (114, .union 391 92), (60, .union 391 93), (172, .union 391 101),
  (208, .union 391 106), (231, .union 391 108), (163, .union 391 113), (208, .union 391 114), (68, .union 391 116),
  (283, .union 391 120), (73, .union 391 121), (97, .union 391 122), (184, .union 391 124), (119, .union 393 116),
  (109, .union 394 391), (101, .union 396 391), (119, .union 401 391), (12, .union 402 27), (107, .union 402 391),
  (33, .union 404 29), (1, .union 404 108), (163, .union 408 27), (83, .union 412 389), (90, .union 417 27),
  (69, .union 417 391), (36, .union 418 27), (49, .union 421 391), (49, .union 422 391), (35, .union 424 27),
  (193, .union 424 391), (7, .union 424 409), (60, .union 425 107), (17, .union 426 124), (83, .union 428 27),
  (58, .union 428 426), (24, .union 432 51), (132, .union 432 99), (31, .union 432 391), (49, .union 433 51),
  (43, .union 433 387), (92, .union 434 391), (47, .union 436 27), (95, .union 436 45), (105, .union 440 27),
  (7, .union 440 58), (5, .union 444 113), (33, .union 444 425), (107, .union 449 27), (44, .union 449 92),
  (8, .union 449 444), (159, .union 450 27), (49, .union 452 58), (81, .union 452 89), (69, .union 452 391),
  (49, .union 453 391), (49, .union 454 391), (41, .union 456 85), (92, .union 456 86), (77, .union 456 391),
  (58, .union 457 396), (33, .union 457 404), (92, .union 458 404), (26, .union 460 105), (5, .union 460 390),
  (235, .union 464 391), (7, .union 466 113), (11, .union 466 460), (51, .union 468 117), (90, .union 468 391),
  (6, .union 472 54), (18, .union 472 58), (73, .union 472 105), (3, .union 472 390), (78, .union 472 391),
  (7, .union 472 409), (5, .union 476 444), (160, .union 480 27), (60, .union 480 115), (55, .union 480 122),
  (39, .union 481 109), (85, .union 481 391), (17, .union 481 426), (33, .union 482 27), (109, .union 482 118),
  (10, .union 484 30), (23, .union 484 466), (108, .union 488 102), (67, .union 488 109), (51, .union 492 466),
  (179, .union 496 27), (1, .union 496 61), (3, .union 496 109), (79, .union 500 121), (30, .union 500 465),
  (54, .union 504 29), (90, .union 504 110), (16, .union 504 391), (83, .union 1539 391), (76, .union 1541 27),
  (48, .union 1541 391), (124, .union 1542 391), (159, .union 1545 391), (43, .union 1546 27), (116, .union 1546 391),
  (199, .union 1548 391), (49, .union 1549 391), (49, .union 1550 27), (159, .union 1553 391), (159, .union 1554 391),
  (199, .union 1556 27), (49, .union 1557 92), (49, .union 1558 391), (235, .union 1560 391), (73, .union 1561 27),
  (19, .union 1561 391), (92, .union 1562 391), (142, .union 1564 391), (199, .union 1569 391), (131, .union 1570 27),
  (68, .union 1570 391), (9, .union 1571 54), (40, .union 1571 83), (240, .union 1572 27), (99, .union 1573 391),
  (99, .union 1574 27), (275, .union 1576 391), (142, .union 1577 391), (142, .union 1578 391), (78, .union 1580 27),
  (113, .union 1580 391), (275, .union 1584 391), (142, .union 1585 391), (103, .union 1586 391), (31, .union 1586 408),
  (7, .union 1586 484), (16, .union 1588 23), (23, .union 1588 27), (152, .union 1588 391), (68, .union 1592 27),
  (43, .union 1592 410), (123, .union 1592 418), (51, .union 1593 496), (51, .union 1594 116), (109, .union 1596 105),
  (199, .union 1601 391), (117, .union 1602 27), (83, .union 1602 391), (49, .union 1603 391), (240, .union 1604 27),
  (74, .union 1605 27), (72, .union 1606 27), (26, .union 1606 391), (19, .union 1608 110), (256, .union 1608 391),
  (142, .union 1609 391), (142, .union 1610 391), (132, .union 1612 391), (59, .union 1612 488), (275, .union 1616 391),
  (142, .union 1617 391), (142, .union 1618 391), (54, .union 1620 27), (113, .union 1620 391), (24, .union 1620 484),
  (82, .union 1624 27), (127, .union 1624 484), (25, .union 1624 1605), (5, .union 1625 29), (46, .union 1625 476),
  (7, .union 1626 86), (44, .union 1626 440), (57, .union 1632 39), (259, .union 1632 391), (22, .union 1633 391),
  (169, .union 1633 420), (99, .union 1634 391), (240, .union 1636 27), (3, .union 1638 78), (175, .union 1640 27),
  (46, .union 1640 43), (6, .union 1640 58), (51, .union 1640 497), (58, .union 1641 492), (51, .union 1641 1628),
  (51, .union 1642 498), (58, .union 1642 1628), (161, .union 1644 27), (7, .union 1644 78), (121, .union 1648 27),
  (23, .union 1648 85), (2, .union 1648 420), (51, .union 1648 489), (51, .union 1648 490), (42, .union 1649 85),
  (62, .union 1649 1634), (6, .union 1649 1640), (64, .union 1650 102), (17, .union 1650 103), (28, .union 1650 420),
  (167, .union 1652 27), (60, .union 1656 94), (57, .union 1656 117), (1, .union 1656 457), (100, .union 1656 460),
  (3, .union 1660 113), (25, .union 1660 456), (34, .union 1660 1638), (226, .union 1920 27), (82, .union 1921 27),
  (54, .union 1922 391), (28, .union 1922 440), (102, .union 1924 27), (30, .union 1924 391), (156, .union 1928 27),
  (11, .union 1928 58), (8, .union 1928 391), (39, .union 1932 27), (11, .union 1936 116), (164, .union 1936 391),
  (39, .union 1940 27), (90, .union 1944 391), (224, .union 1952 27), (39, .union 1953 27), (39, .union 1954 27),
  (89, .union 1956 391), (8, .union 1956 1648), (148, .union 1960 27), (148, .union 1968 27), (29, .union 1976 113),
  (10, .union 1976 394), (224, .union 1984 27), (39, .union 1985 27), (39, .union 1986 27), (97, .union 1988 391),
  (148, .union 1992 27), (148, .union 2000 27), (9, .union 2008 412), (30, .union 2008 1634), (206, .union 2016 391),
  (48, .union 2020 432), (58, .union 2024 1637), (21, .union 2024 1638), (27, .union 2024 1648), (16, .union 2032 108),
  (28, .union 2032 409), (62, .union 2032 465), (1100, .known 2047), (650, .known 2046), (650, .known 2045),
  (744, .known 2043), (826, .known 2039), (826, .known 2031), (921, .known 2015), (921, .known 1983),
  (82, .fixed 7 false), (109, .fixed 11 false), (140, .fixed 13 false), (140, .fixed 14 false), (109, .fixed 19 false),
  (140, .fixed 21 false), (140, .fixed 22 false), (168, .fixed 25 false), (168, .fixed 26 false), (199, .fixed 28 false),
  (140, .fixed 35 false), (172, .fixed 37 false), (172, .fixed 38 false), (199, .fixed 41 false), (199, .fixed 42 false),
  (230, .fixed 44 false), (199, .fixed 49 false), (199, .fixed 50 false), (230, .fixed 52 false), (258, .fixed 56 false),
  (140, .fixed 67 false), (172, .fixed 69 false), (172, .fixed 70 false), (199, .fixed 73 false), (199, .fixed 74 false),
  (230, .fixed 76 false), (199, .fixed 81 false), (199, .fixed 82 false), (230, .fixed 84 false), (258, .fixed 88 false),
  (230, .fixed 97 false), (230, .fixed 98 false), (262, .fixed 100 false), (289, .fixed 104 false), (289, .fixed 112 false),
  (161, .fixed 385 false), (161, .fixed 386 false), (193, .fixed 388 false), (220, .fixed 392 false), (220, .fixed 400 false),
  (251, .fixed 416 false), (251, .fixed 448 false), (193, .fixed 1537 false), (193, .fixed 1538 false), (224, .fixed 1540 false),
  (251, .fixed 1544 false), (251, .fixed 1552 false), (283, .fixed 1568 false), (283, .fixed 1600 false), (11416, .fixed 391 true),
  (6385, .fixed 27 true)]

def sevenTree0Node8 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix8 :=
  .leaf sevenTree0Combo8 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix8
    sevenTree0Combo8 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node8

end UnionClosedBoundary.FiniteMask
