import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo16 : ShapeLPCombo 11 := [
  (17, .score 0), (17, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (29, .score 6), (13, .score 8), (7, .score 9), (120, .union 67 7), (120, .union 67 11),
  (206, .union 67 13), (66, .union 67 15), (123, .union 67 19), (176, .union 67 21), (43, .union 67 23),
  (178, .union 67 25), (41, .union 67 26), (283, .union 67 28), (47, .union 76 30), (53, .union 79 30),
  (3, .union 83 29), (38, .union 84 26), (12, .union 88 22), (3, .union 88 29), (86, .union 92 29),
  (18, .union 97 14), (91, .union 100 67), (36, .union 101 67), (30, .union 102 67), (156, .union 104 67),
  (2, .union 105 67), (136, .union 108 67), (114, .union 109 67), (156, .union 112 67), (2, .union 114 67),
  (136, .union 116 67), (131, .union 117 67), (136, .union 120 67), (94, .union 124 67), (69, .union 259 67),
  (151, .union 261 67), (146, .union 262 67), (17, .union 263 21), (7, .union 263 67), (151, .union 265 67),
  (146, .union 266 67), (17, .union 267 27), (7, .union 267 67), (229, .union 268 67), (88, .union 269 67),
  (124, .union 270 67), (151, .union 273 67), (146, .union 274 67), (17, .union 275 27), (7, .union 275 67),
  (229, .union 276 67), (13, .union 277 30), (88, .union 277 67), (124, .union 278 67), (229, .union 280 67),
  (9, .union 281 27), (88, .union 281 67), (124, .union 282 67), (230, .union 284 67), (87, .union 285 67),
  (79, .union 286 67), (63, .union 324 22), (13, .union 336 21), (101, .union 352 67), (66, .union 356 67),
  (66, .union 360 67), (66, .union 368 67), (8, .union 385 22), (182, .union 385 67), (28, .union 386 25),
  (61, .union 386 67), (268, .union 388 67), (35, .union 389 14), (70, .union 389 26), (101, .union 390 67),
  (25, .union 392 15), (61, .union 392 22), (108, .union 392 29), (180, .union 393 67), (174, .union 394 67),
  (3, .union 395 27), (15, .union 395 67), (280, .union 396 67), (148, .union 397 67), (89, .union 398 67),
  (268, .union 400 67), (47, .union 401 14), (51, .union 401 23), (43, .union 401 31), (3, .union 402 11),
  (16, .union 402 67), (18, .union 403 67), (280, .union 404 67), (148, .union 405 67), (88, .union 406 67),
  (280, .union 408 67), (96, .union 409 67), (140, .union 410 67), (270, .union 412 67), (201, .union 413 67),
  (145, .union 414 67), (66, .union 464 67), (116, .union 480 67), (70, .union 484 67), (70, .union 488 67),
  (70, .union 496 67), (69, .union 1537 67), (33, .union 1537 281), (46, .union 1537 390), (88, .union 1537 448),
  (130, .union 1538 67), (62, .union 1538 328), (39, .union 1538 401), (31, .union 1540 73), (34, .union 1540 74),
  (3, .union 1540 82), (34, .union 1540 105), (29, .union 1540 114), (147, .union 1540 402), (9, .union 1541 73),
  (32, .union 1541 98), (36, .union 1541 387), (52, .union 1541 398), (201, .union 1542 67), (81, .union 1543 67),
  (282, .union 1544 67), (32, .union 1544 82), (29, .union 1545 69), (23, .union 1545 76), (103, .union 1545 88),
  (36, .union 1545 113), (52, .union 1546 409), (66, .union 1546 456), (340, .union 1548 67), (77, .union 1549 67),
  (60, .union 1549 97), (30, .union 1550 106), (282, .union 1552 67), (10, .union 1552 69), (9, .union 1552 70),
  (14, .union 1552 448), (46, .union 1553 76), (79, .union 1553 84), (66, .union 1553 452), (48, .union 1553 1550),
  (26, .union 1554 70), (65, .union 1554 100), (13, .union 1554 387), (52, .union 1554 406), (3, .union 1555 15),
  (6, .union 1555 30), (41, .union 1555 98), (251, .union 1556 67), (39, .union 1556 81), (50, .union 1556 386),
  (166, .union 1557 67), (50, .union 1558 336), (24, .union 1558 387), (76, .union 1558 389), (7, .union 1558 402),
  (27, .union 1559 392), (249, .union 1560 67), (18, .union 1560 391), (47, .union 1560 392), (168, .union 1561 67),
  (46, .union 1561 386), (3, .union 1562 7), (42, .union 1562 269), (27, .union 1563 390), (343, .union 1564 67),
  (84, .union 1565 67), (146, .union 1566 67), (52, .union 1600 26), (96, .union 1600 1565), (26, .union 1601 1560),
  (20, .union 1602 1562), (29, .union 1603 277), (101, .union 1604 14), (25, .union 1604 1566), (37, .union 1608 1541),
  (34, .union 1608 1554), (55, .union 1608 1557), (3, .union 1612 1546), (79, .union 1612 1562), (57, .union 1616 22),
  (69, .union 1616 30), (38, .union 1620 1545), (44, .union 1620 1554), (32, .union 1624 1542), (4, .union 1624 1549),
  (45, .union 1624 1550), (176, .union 1632 67), (21, .union 1633 67), (13, .union 1634 67), (143, .union 1636 67),
  (143, .union 1640 67), (87, .union 1644 67), (143, .union 1648 67), (88, .union 1652 67), (87, .union 1656 67),
  (213, .union 1792 67), (46, .union 1792 1550), (170, .union 1793 67), (74, .union 1794 1541), (10, .union 1794 1545),
  (79, .union 1794 1549), (6, .union 1795 30), (270, .union 1796 67), (136, .union 1797 67), (128, .union 1798 67),
  (270, .union 1800 67), (135, .union 1801 67), (128, .union 1802 67), (257, .union 1804 67), (79, .union 1805 67),
  (116, .union 1806 67), (270, .union 1808 67), (136, .union 1809 67), (128, .union 1810 67), (258, .union 1812 67),
  (79, .union 1813 67), (70, .union 1814 67), (257, .union 1816 67), (112, .union 1817 67), (70, .union 1818 67),
  (223, .union 1820 67), (56, .union 1856 1558), (57, .union 1888 67), (320, .union 1920 67), (94, .union 1921 1546),
  (41, .union 1921 1555), (61, .union 1921 1562), (48, .union 1922 27), (130, .union 1922 67), (11, .union 1922 1543),
  (319, .union 1924 67), (150, .union 1925 67), (1, .union 1925 1546), (142, .union 1926 67), (319, .union 1928 67),
  (151, .union 1929 67), (142, .union 1930 67), (295, .union 1932 67), (319, .union 1936 67), (151, .union 1937 67),
  (141, .union 1938 67), (1, .union 1938 1557), (295, .union 1940 67), (83, .union 1941 67), (329, .union 1942 67),
  (342, .union 1944 67), (134, .union 1948 1539), (19, .union 1948 1546), (64, .union 1948 1547), (27, .union 1948 1551),
  (7, .union 1948 1561), (14, .union 1984 1540), (44, .union 1984 1550), (23, .union 2016 1540), (27, .union 2016 1547),
  (8, .union 2016 1562), (1100, .known 2047), (650, .known 2046), (636, .known 2045), (883, .known 2043),
  (883, .known 2039), (883, .known 2031), (1000, .known 2015), (1000, .known 1919), (20419, .fixed 67 true)]

def sevenTree8Node16 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix16 :=
  .leaf sevenTree8Combo16 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix16
    sevenTree8Combo16 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node16

end UnionClosedBoundary.FiniteMask
