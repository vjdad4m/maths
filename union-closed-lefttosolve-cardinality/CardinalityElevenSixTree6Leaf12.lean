import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo12 : ShapeLPCombo 11 := [
  (23, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (13, .score 6), (29, .score 7), (11, .score 9), (2, .union 97 11), (7, .union 97 19),
  (38, .union 98 22), (66, .union 98 28), (53, .union 98 29), (35, .union 100 26), (13, .union 100 27),
  (31, .union 101 26), (26, .union 112 22), (156, .union 385 7), (102, .union 385 11), (102, .union 385 13),
  (208, .union 385 14), (155, .union 385 21), (209, .union 385 22), (122, .union 385 25), (208, .union 385 26),
  (206, .union 385 28), (277, .union 385 30), (61, .union 385 31), (107, .union 385 67), (108, .union 385 69),
  (225, .union 385 70), (69, .union 385 71), (108, .union 385 73), (225, .union 385 74), (70, .union 385 75),
  (226, .union 385 76), (71, .union 385 77), (221, .union 385 78), (8, .union 385 79), (108, .union 385 81),
  (225, .union 385 82), (69, .union 385 83), (226, .union 385 84), (70, .union 385 85), (221, .union 385 86),
  (8, .union 385 87), (226, .union 385 88), (71, .union 385 89), (221, .union 385 90), (8, .union 385 91),
  (222, .union 385 92), (218, .union 385 93), (193, .union 385 94), (141, .union 385 97), (98, .union 385 98),
  (123, .union 385 99), (219, .union 385 100), (275, .union 385 102), (1, .union 385 103), (219, .union 385 104),
  (275, .union 385 106), (76, .union 385 107), (276, .union 385 108), (74, .union 385 109), (259, .union 385 110),
  (219, .union 385 112), (275, .union 385 114), (78, .union 385 115), (276, .union 385 116), (75, .union 385 117),
  (323, .union 385 118), (276, .union 385 120), (74, .union 385 121), (259, .union 385 122), (260, .union 385 124),
  (320, .union 385 126), (77, .union 386 101), (2, .union 386 104), (1, .union 386 105), (2, .union 386 112),
  (2, .union 388 98), (1, .union 388 112), (6, .union 390 104), (124, .union 390 105), (20, .union 391 112),
  (33, .union 391 113), (2, .union 400 109), (103, .union 402 385), (71, .union 408 385), (3, .union 414 115),
  (3, .union 448 11), (5, .union 448 19), (1, .union 448 21), (97, .union 448 27), (68, .union 450 385),
  (69, .union 452 385), (69, .union 456 385), (8, .union 460 414), (69, .union 464 385), (6, .union 468 103),
  (2, .union 468 121), (8, .union 472 388), (2, .union 480 28), (71, .union 480 29), (50, .union 480 410),
  (13, .union 482 13), (59, .union 482 396), (1, .union 482 408), (38, .union 484 19), (35, .union 484 25),
  (23, .union 488 404), (51, .union 488 405), (73, .union 496 396), (41, .union 1537 104), (121, .union 1537 385),
  (279, .union 1538 385), (92, .union 1539 409), (46, .union 1539 412), (21, .union 1540 27), (252, .union 1540 385),
  (6, .union 1540 408), (91, .union 1541 394), (16, .union 1541 402), (32, .union 1541 410), (264, .union 1542 385),
  (26, .union 1542 392), (63, .union 1543 385), (29, .union 1543 400), (198, .union 1544 385), (82, .union 1544 406),
  (47, .union 1545 23), (65, .union 1545 404), (29, .union 1545 481), (233, .union 1546 385), (47, .union 1546 388),
  (9, .union 1546 404), (93, .union 1547 385), (280, .union 1548 385), (11, .union 1548 402), (44, .union 1549 385),
  (12, .union 1549 386), (38, .union 1549 400), (278, .union 1550 385), (23, .union 1551 103), (279, .union 1552 385),
  (3, .union 1553 15), (95, .union 1553 385), (40, .union 1553 394), (1, .union 1553 397), (290, .union 1554 385),
  (37, .union 1555 385), (55, .union 1555 388), (291, .union 1556 385), (34, .union 1557 385), (60, .union 1557 392),
  (277, .union 1558 385), (22, .union 1559 103), (291, .union 1560 385), (33, .union 1561 385), (61, .union 1561 386),
  (278, .union 1562 385), (23, .union 1563 103), (279, .union 1564 385), (24, .union 1565 385), (241, .union 1566 385),
  (231, .union 1600 385), (57, .union 1601 385), (12, .union 1601 392), (8, .union 1601 400), (228, .union 1602 385),
  (16, .union 1603 385), (229, .union 1604 385), (17, .union 1605 385), (201, .union 1606 385), (229, .union 1608 385),
  (18, .union 1609 385), (202, .union 1610 385), (203, .union 1612 385), (229, .union 1616 385), (17, .union 1617 385),
  (201, .union 1618 385), (202, .union 1620 385), (203, .union 1624 385), (153, .union 1628 385), (283, .union 1632 385),
  (57, .union 1633 385), (26, .union 1633 392), (267, .union 1634 385), (268, .union 1636 385), (229, .union 1638 385),
  (269, .union 1640 385), (168, .union 1641 385), (229, .union 1642 385), (231, .union 1644 385), (268, .union 1648 385),
  (229, .union 1650 385), (230, .union 1652 385), (231, .union 1656 385), (7, .union 1920 30), (24, .union 1920 31),
  (16, .union 1920 101), (91, .union 1920 113), (17, .union 1921 15), (10, .union 1921 98), (34, .union 1922 404),
  (3, .union 1922 405), (53, .union 1922 408), (32, .union 1923 13), (10, .union 1923 29), (38, .union 1923 412),
  (48, .union 1924 11), (44, .union 1924 19), (55, .union 1925 19), (20, .union 1926 400), (7, .union 1928 19),
  (85, .union 1928 23), (1, .union 1929 407), (21, .union 1930 400), (22, .union 1932 400), (9, .union 1936 13),
  (83, .union 1936 398), (66, .union 1937 14), (111, .union 1937 15), (20, .union 1938 388), (22, .union 1940 392),
  (22, .union 1944 388), (16, .union 1984 400), (9, .union 2016 392), (1100, .known 2047), (521, .known 2046),
  (872, .known 2045), (874, .known 2043), (875, .known 2039), (874, .known 2031), (1000, .known 2015),
  (20359, .fixed 385 true)]

def sixTree6Node12 : ShapeUnsat 11 sixTree6Shape sixTree6Fix12 :=
  .leaf sixTree6Combo12 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix12
    sixTree6Combo12 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node12

end UnionClosedBoundary.FiniteMask
