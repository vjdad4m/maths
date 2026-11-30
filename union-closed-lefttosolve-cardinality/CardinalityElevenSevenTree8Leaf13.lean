import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo13 : ShapeLPCombo 11 := [
  (11, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (28, .score 6), (20, .score 8), (10, .score 9), (16, .union 86 30), (35, .union 92 30),
  (3, .union 92 86), (105, .union 116 29), (31, .union 263 27), (12, .union 263 89), (42, .union 263 99),
  (4, .union 271 122), (28, .union 277 31), (13, .union 281 31), (33, .union 282 31), (110, .union 321 278),
  (110, .union 321 284), (69, .union 387 27), (65, .union 389 15), (71, .union 390 23), (35, .union 390 102),
  (131, .union 393 321), (11, .union 393 336), (54, .union 395 27), (127, .union 396 15), (6, .union 397 282),
  (62, .union 398 397), (248, .union 399 321), (6, .union 401 23), (73, .union 401 390), (40, .union 402 281),
  (19, .union 404 86), (40, .union 404 387), (191, .union 407 321), (118, .union 408 23), (4, .union 409 270),
  (12, .union 410 401), (170, .union 411 321), (154, .union 1537 321), (11, .union 1537 324), (9, .union 1537 328),
  (48, .union 1537 389), (14, .union 1537 395), (20, .union 1537 396), (273, .union 1538 321), (95, .union 1539 270),
  (32, .union 1539 277), (23, .union 1539 321), (27, .union 1539 352), (45, .union 1539 389), (20, .union 1539 394),
  (9, .union 1540 75), (34, .union 1540 78), (34, .union 1540 90), (81, .union 1540 105), (4, .union 1540 109),
  (72, .union 1540 113), (4, .union 1540 121), (4, .union 1540 283), (124, .union 1541 394), (25, .union 1541 396),
  (104, .union 1542 106), (45, .union 1542 267), (25, .union 1542 275), (66, .union 1542 401), (12, .union 1543 77),
  (58, .union 1543 398), (37, .union 1544 267), (60, .union 1544 275), (32, .union 1544 281), (2, .union 1544 404),
  (69, .union 1544 405), (8, .union 1544 410), (65, .union 1544 448), (10, .union 1545 71), (11, .union 1545 99),
  (4, .union 1545 103), (16, .union 1545 395), (139, .union 1545 402), (19, .union 1545 406), (42, .union 1545 408),
  (27, .union 1546 122), (8, .union 1546 279), (8, .union 1546 285), (32, .union 1546 394), (8, .union 1546 396),
  (27, .union 1546 405), (15, .union 1546 406), (69, .union 1546 480), (55, .union 1547 410), (123, .union 1547 412),
  (80, .union 1548 101), (13, .union 1548 113), (61, .union 1548 114), (27, .union 1548 269), (86, .union 1548 406),
  (49, .union 1549 403), (119, .union 1549 404), (5, .union 1550 101), (45, .union 1550 114), (5, .union 1550 116),
  (35, .union 1550 118), (12, .union 1550 393), (88, .union 1550 409), (12, .union 1552 83), (72, .union 1552 102),
  (31, .union 1552 110), (8, .union 1552 270), (45, .union 1552 387), (92, .union 1552 391), (29, .union 1553 99),
  (4, .union 1553 115), (8, .union 1553 117), (24, .union 1553 124), (101, .union 1554 120), (58, .union 1554 269),
  (24, .union 1554 397), (67, .union 1555 282), (2, .union 1556 71), (15, .union 1556 85), (107, .union 1556 108),
  (6, .union 1556 120), (11, .union 1556 124), (28, .union 1556 277), (45, .union 1556 410), (30, .union 1557 403),
  (231, .union 1558 321), (127, .union 1559 321), (267, .union 1560 321), (197, .union 1561 321), (227, .union 1562 321),
  (122, .union 1563 321), (231, .union 1564 321), (127, .union 1565 321), (159, .union 1566 321), (18, .union 1567 286),
  (108, .union 1600 1551), (62, .union 1601 30), (2, .union 1602 404), (83, .union 1602 1553), (70, .union 1604 1546),
  (18, .union 1604 1547), (8, .union 1606 1552), (85, .union 1608 1543), (4, .union 1610 1541), (8, .union 1612 1552),
  (8, .union 1618 1556), (12, .union 1620 1550), (8, .union 1624 1556), (25, .union 1632 1550), (132, .union 1632 1555),
  (5, .union 1633 395), (13, .union 1633 403), (19, .union 1633 408), (28, .union 1633 1542), (92, .union 1634 1541),
  (45, .union 1636 1543), (51, .union 1636 1554), (92, .union 1640 1553), (96, .union 1648 321), (5, .union 1652 1553),
  (90, .union 1792 29), (42, .union 1792 30), (9, .union 1792 322), (38, .union 1792 352), (2, .union 1792 406),
  (6, .union 1792 1549), (3, .union 1792 1556), (38, .union 1793 27), (65, .union 1793 31), (32, .union 1793 1554),
  (61, .union 1794 30), (26, .union 1794 1549), (70, .union 1794 1557), (32, .union 1795 1540), (33, .union 1795 1557),
  (160, .union 1796 321), (69, .union 1797 321), (96, .union 1798 321), (157, .union 1800 321), (65, .union 1801 321),
  (92, .union 1802 321), (96, .union 1804 321), (160, .union 1808 321), (69, .union 1809 321), (96, .union 1810 321),
  (103, .union 1812 321), (12, .union 1816 286), (14, .union 1816 1551), (70, .union 1816 1557), (191, .union 1920 321),
  (25, .union 1920 1600), (13, .union 1920 1616), (5, .union 1921 286), (32, .union 1921 414), (39, .union 1921 1556),
  (3, .union 1921 1561), (75, .union 1921 1616), (181, .union 1922 321), (68, .union 1923 321), (185, .union 1924 321),
  (120, .union 1925 321), (105, .union 1926 321), (181, .union 1928 321), (68, .union 1929 321), (132, .union 1930 321),
  (105, .union 1932 321), (185, .union 1936 321), (72, .union 1937 321), (105, .union 1938 321), (109, .union 1940 321),
  (105, .union 1944 321), (1100, .known 2047), (779, .known 2046), (831, .known 2045), (838, .known 2043),
  (831, .known 2039), (838, .known 2031), (1000, .known 2015), (1000, .known 1919), (74, .fixed 67 false),
  (77, .fixed 69 false), (94, .fixed 70 false), (74, .fixed 73 false), (92, .fixed 74 false), (94, .fixed 76 false),
  (77, .fixed 81 false), (94, .fixed 82 false), (97, .fixed 84 false), (94, .fixed 88 false), (131, .fixed 259 false),
  (133, .fixed 261 false), (150, .fixed 262 false), (131, .fixed 265 false), (148, .fixed 266 false), (150, .fixed 268 false),
  (133, .fixed 273 false), (150, .fixed 274 false), (153, .fixed 276 false), (150, .fixed 280 false), (216, .fixed 7 false),
  (214, .fixed 11 false), (216, .fixed 13 false), (234, .fixed 14 false), (216, .fixed 19 false), (219, .fixed 21 false),
  (236, .fixed 22 false), (216, .fixed 25 false), (234, .fixed 26 false), (236, .fixed 28 false), (131, .fixed 97 false),
  (148, .fixed 98 false), (150, .fixed 100 false), (148, .fixed 104 false), (150, .fixed 112 false), (187, .fixed 385 false),
  (204, .fixed 386 false), (207, .fixed 388 false), (204, .fixed 392 false), (207, .fixed 400 false), (6273, .fixed 321 true)]

def sevenTree8Node13 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix13 :=
  .leaf sevenTree8Combo13 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix13
    sevenTree8Combo13 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node13

end UnionClosedBoundary.FiniteMask
