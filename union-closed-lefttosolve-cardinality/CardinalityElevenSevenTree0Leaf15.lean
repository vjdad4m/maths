import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo15 : ShapeLPCombo 11 := [
  (22, .score 0), (18, .score 1), (18, .score 2), (3, .score 3), (4, .score 4),
  (5, .score 5), (6, .score 6), (15, .score 7), (10, .score 9), (112, .union 30 7),
  (26, .union 45 7), (102, .union 46 7), (96, .union 54 7), (138, .union 56 7), (71, .union 62 7),
  (48, .union 77 7), (92, .union 78 7), (52, .union 83 7), (9, .union 85 7), (86, .union 86 7),
  (223, .union 88 7), (27, .union 88 61), (1, .union 88 62), (31, .union 89 59), (42, .union 99 7),
  (42, .union 101 7), (76, .union 102 7), (238, .union 104 7), (246, .union 112 7), (338, .union 120 7),
  (3840, .union 385 7), (78, .union 385 27), (78, .union 385 29), (68, .union 385 43), (42, .union 385 45),
  (62, .union 385 51), (62, .union 385 53), (194, .union 385 58), (194, .union 385 60), (58, .union 385 75),
  (10, .union 385 77), (52, .union 386 112), (119, .union 388 89), (181, .union 391 56), (198, .union 391 57),
  (4, .union 391 61), (177, .union 391 105), (107, .union 391 106), (49, .union 391 108), (171, .union 391 113),
  (205, .union 391 114), (53, .union 391 116), (165, .union 391 121), (206, .union 391 122), (38, .union 391 124),
  (70, .union 393 116), (3, .union 393 120), (178, .union 394 7), (107, .union 396 7), (138, .union 401 7),
  (142, .union 402 7), (30, .union 402 396), (13, .union 404 7), (62, .union 404 90), (31, .union 404 110),
  (157, .union 408 7), (142, .union 408 124), (9, .union 408 387), (91, .union 410 7), (19, .union 410 388),
  (146, .union 412 7), (20, .union 412 393), (128, .union 417 7), (162, .union 418 7), (18, .union 420 7),
  (298, .union 424 7), (30, .union 425 7), (65, .union 426 104), (68, .union 426 108), (82, .union 428 7),
  (71, .union 428 425), (197, .union 432 7), (40, .union 432 118), (6, .union 433 109), (23, .union 433 116),
  (84, .union 434 7), (60, .union 434 433), (139, .union 436 7), (153, .union 440 7), (8, .union 441 88),
  (37, .union 442 60), (19, .union 449 7), (152, .union 450 7), (152, .union 452 7), (274, .union 456 7),
  (62, .union 457 391), (38, .union 457 396), (91, .union 458 7), (36, .union 458 404), (37, .union 460 58),
  (56, .union 460 410), (15, .union 460 433), (256, .union 464 7), (17, .union 464 110), (9, .union 464 389),
  (65, .union 465 7), (27, .union 465 404), (81, .union 466 391), (34, .union 468 7), (100, .union 468 449),
  (300, .union 472 7), (60, .union 473 7), (109, .union 474 7), (85, .union 476 7), (24, .union 476 385),
  (272, .union 480 7), (59, .union 481 116), (20, .union 481 426), (60, .union 482 7), (121, .union 484 7),
  (239, .union 488 7), (48, .union 488 482), (19, .union 489 93), (27, .union 489 460), (207, .union 490 385),
  (5, .union 492 92), (11, .union 492 425), (13, .union 492 482), (154, .union 496 7), (26, .union 496 124),
  (100, .union 496 386), (237, .union 498 385), (263, .union 504 7), (19, .union 504 91), (45, .union 506 7),
  (218, .union 508 385), (77, .union 1537 7), (55, .union 1537 92), (124, .union 1538 409), (53, .union 1539 7),
  (105, .union 1540 7), (60, .union 1540 94), (20, .union 1542 88), (89, .union 1543 420), (222, .union 1546 7),
  (1, .union 1546 440), (38, .union 1548 89), (152, .union 1553 7), (14, .union 1553 458), (217, .union 1554 391),
  (6, .union 1555 107), (6, .union 1555 391), (78, .union 1556 7), (59, .union 1556 500), (263, .union 1560 7),
  (55, .union 1560 420), (3, .union 1560 442), (32, .union 1560 444), (66, .union 1562 441), (83, .union 1562 442),
  (34, .union 1562 1561), (57, .union 1564 7), (43, .union 1564 85), (54, .union 1564 432), (13, .union 1564 1561),
  (160, .union 1569 90), (12, .union 1569 1557), (41, .union 1570 7), (20, .union 1570 1547), (204, .union 1572 7),
  (2, .union 1572 1545), (337, .union 1576 7), (3, .union 1576 404), (3, .union 1576 1558), (136, .union 1577 92),
  (4, .union 1577 1538), (61, .union 1578 1556), (120, .union 1578 1561), (26, .union 1578 1577), (3, .union 1580 434),
  (158, .union 1580 440), (47, .union 1580 1537), (336, .union 1584 7), (10, .union 1585 7), (25, .union 1585 92),
  (87, .union 1585 1548), (200, .union 1586 391), (200, .union 1588 391), (366, .union 1592 7), (57, .union 1593 7),
  (82, .union 1593 385), (187, .union 1594 385), (29, .union 1596 7), (158, .union 1596 385), (162, .union 1601 7),
  (67, .union 1602 7), (129, .union 1602 391), (180, .union 1604 391), (17, .union 1604 1553), (29, .union 1606 7),
  (158, .union 1608 7), (174, .union 1608 391), (57, .union 1609 108), (97, .union 1609 391), (195, .union 1610 7),
  (195, .union 1612 391), (326, .union 1616 7), (146, .union 1617 391), (37, .union 1618 7), (151, .union 1618 391),
  (188, .union 1620 391), (302, .union 1624 7), (51, .union 1624 393), (124, .union 1625 7), (137, .union 1626 1545),
  (36, .union 1626 1585), (44, .union 1628 7), (10, .union 1628 492), (316, .union 1632 7), (40, .union 1633 1538),
  (40, .union 1633 1540), (53, .union 1633 1564), (64, .union 1634 7), (14, .union 1634 456), (97, .union 1634 1548),
  (20, .union 1636 386), (37, .union 1636 497), (38, .union 1636 1538), (51, .union 1636 1558), (11, .union 1636 1561),
  (341, .union 1640 7), (109, .union 1641 7), (39, .union 1642 7), (119, .union 1642 1628), (158, .union 1644 385),
  (307, .union 1648 7), (7, .union 1648 436), (20, .union 1648 1549), (63, .union 1649 7), (26, .union 1649 500),
  (11, .union 1650 1649), (130, .union 1652 7), (19, .union 1652 444), (345, .union 1656 7), (41, .union 1657 7),
  (21, .union 1657 385), (119, .union 1658 7), (119, .union 1660 7), (283, .union 1920 7), (93, .union 1921 7),
  (33, .union 1922 388), (43, .union 1922 390), (59, .union 1922 391), (31, .union 1924 88), (104, .union 1924 106),
  (301, .union 1928 7), (61, .union 1929 7), (80, .union 1930 7), (31, .union 1930 385), (110, .union 1932 7),
  (288, .union 1936 7), (6, .union 1936 460), (53, .union 1937 7), (102, .union 1938 385), (102, .union 1940 385),
  (298, .union 1944 7), (7, .union 1945 7), (64, .union 1946 7), (64, .union 1948 7), (281, .union 1952 7),
  (38, .union 1953 7), (87, .union 1954 7), (87, .union 1956 7), (283, .union 1960 7), (47, .union 1962 7),
  (47, .union 1964 7), (254, .union 1968 7), (20, .union 1968 385), (37, .union 1970 7), (37, .union 1972 7),
  (38, .union 1976 108), (45, .union 1976 1542), (61, .union 1976 1550), (119, .union 1976 1570), (189, .union 1978 385),
  (284, .union 1980 385), (269, .union 1984 7), (24, .union 1985 7), (73, .union 1986 385), (73, .union 1988 385),
  (240, .union 1992 7), (28, .union 1992 385), (2, .union 1993 1556), (4, .union 1994 396), (27, .union 1994 1570),
  (30, .union 1996 7), (224, .union 2000 7), (36, .union 2000 385), (20, .union 2002 7), (20, .union 2004 7),
  (22, .union 2008 1542), (49, .union 2008 1545), (36, .union 2008 1562), (139, .union 2008 1650), (245, .union 2016 7),
  (3, .union 2018 7), (3, .union 2020 7), (7, .union 2024 398), (72, .union 2024 444), (55, .union 2024 492),
  (53, .union 2024 1541), (42, .union 2024 1574), (167, .union 2032 385), (53, .union 2032 466), (16, .union 2033 1556),
  (20, .union 2033 1636), (190, .union 2040 385), (1100, .known 2047), (540, .known 2046), (619, .known 2045),
  (619, .known 2043), (935, .known 2039), (921, .known 2031), (898, .known 2015), (875, .known 1983),
  (20704, .fixed 7 true), (199, .fixed 25 false), (225, .fixed 26 false), (225, .fixed 28 false), (191, .fixed 41 false),
  (217, .fixed 42 false), (217, .fixed 44 false), (186, .fixed 49 false), (213, .fixed 50 false), (213, .fixed 52 false),
  (183, .fixed 73 false), (210, .fixed 74 false), (210, .fixed 76 false), (179, .fixed 81 false), (205, .fixed 82 false),
  (205, .fixed 84 false), (171, .fixed 97 false), (197, .fixed 98 false), (197, .fixed 100 false), (98, .fixed 11 false),
  (98, .fixed 13 false), (124, .fixed 14 false), (93, .fixed 19 false), (93, .fixed 21 false), (120, .fixed 22 false),
  (85, .fixed 35 false), (85, .fixed 37 false), (112, .fixed 38 false), (78, .fixed 67 false), (78, .fixed 69 false),
  (104, .fixed 70 false), (277, .fixed 392 false), (272, .fixed 400 false), (264, .fixed 416 false), (257, .fixed 448 false),
  (311, .fixed 1544 false), (307, .fixed 1552 false), (299, .fixed 1568 false), (291, .fixed 1600 false), (7127, .fixed 385 true)]

def sevenTree0Node15 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix15 :=
  .leaf sevenTree0Combo15 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix15
    sevenTree0Combo15 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node15

end UnionClosedBoundary.FiniteMask
