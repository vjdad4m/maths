import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo9 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (6, .score 3), (6, .score 4),
  (25, .score 6), (18, .score 8), (12, .score 9), (23, .union 75 71), (23, .union 77 71),
  (23, .union 78 71), (23, .union 83 71), (23, .union 85 71), (23, .union 86 71), (31, .union 99 71),
  (23, .union 101 29), (34, .union 101 30), (11, .union 102 30), (9, .union 102 31), (14, .union 102 92),
  (71, .union 105 27), (48, .union 105 92), (34, .union 106 71), (120, .union 108 71), (9, .union 113 71),
  (120, .union 116 71), (159, .union 120 71), (49, .union 122 29), (51, .union 263 71), (91, .union 267 71),
  (91, .union 269 71), (91, .union 270 71), (91, .union 275 71), (91, .union 277 71), (91, .union 278 71),
  (130, .union 281 71), (130, .union 282 71), (30, .union 283 71), (130, .union 284 71), (30, .union 285 71),
  (18, .union 353 15), (148, .union 387 71), (30, .union 389 15), (128, .union 390 71), (20, .union 390 124),
  (30, .union 391 23), (170, .union 393 71), (18, .union 393 354), (141, .union 394 71), (46, .union 396 23),
  (76, .union 396 71), (34, .union 396 106), (62, .union 397 89), (17, .union 397 107), (34, .union 398 71),
  (153, .union 401 71), (187, .union 402 71), (81, .union 403 71), (46, .union 404 102), (24, .union 405 31),
  (227, .union 408 71), (148, .union 409 71), (109, .union 410 71), (27, .union 411 71), (68, .union 412 23),
  (80, .union 412 71), (18, .union 449 405), (57, .union 464 389), (10, .union 481 27), (10, .union 482 405),
  (25, .union 1539 111), (21, .union 1539 391), (197, .union 1541 71), (17, .union 1542 109), (65, .union 1542 121),
  (66, .union 1542 398), (28, .union 1542 405), (9, .union 1543 71), (52, .union 1543 106), (50, .union 1543 113),
  (57, .union 1545 368), (18, .union 1546 450), (57, .union 1546 456), (114, .union 1546 480), (10, .union 1546 484),
  (37, .union 1546 488), (47, .union 1548 27), (181, .union 1548 71), (49, .union 1549 99), (6, .union 1549 396),
  (64, .union 1549 406), (159, .union 1550 71), (22, .union 1551 101), (18, .union 1551 452), (175, .union 1553 71),
  (17, .union 1553 115), (165, .union 1554 71), (62, .union 1555 90), (17, .union 1555 117), (60, .union 1556 113),
  (120, .union 1556 114), (18, .union 1558 356), (57, .union 1558 360), (19, .union 1558 403), (66, .union 1558 404),
  (17, .union 1559 118), (74, .union 1560 31), (17, .union 1560 110), (61, .union 1560 389), (100, .union 1560 395),
  (106, .union 1561 15), (16, .union 1561 122), (31, .union 1561 124), (23, .union 1561 1559), (150, .union 1562 1557),
  (76, .union 1563 404), (14, .union 1564 124), (21, .union 1564 397), (39, .union 1564 410), (59, .union 1564 496),
  (54, .union 1564 1547), (21, .union 1564 1563), (26, .union 1565 396), (35, .union 1565 401), (36, .union 1565 406),
  (32, .union 1566 1539), (49, .union 1566 1545), (500, .union 1567 71), (42, .union 1602 1555), (24, .union 1602 1560),
  (9, .union 1604 1557), (57, .union 1604 1562), (106, .union 1608 1547), (106, .union 1616 30), (7, .union 1624 1542),
  (41, .union 1624 1549), (121, .union 1632 29), (42, .union 1632 30), (14, .union 1633 1542), (56, .union 1633 1556),
  (26, .union 1634 27), (44, .union 1634 1553), (70, .union 1636 1545), (47, .union 1640 394), (71, .union 1640 1554),
  (118, .union 1648 1539), (39, .union 1656 27), (9, .union 1656 1548), (134, .union 1793 71), (134, .union 1794 71),
  (35, .union 1795 71), (134, .union 1796 71), (35, .union 1797 71), (35, .union 1798 71), (174, .union 1800 71),
  (83, .union 1801 71), (83, .union 1802 71), (83, .union 1804 71), (174, .union 1808 71), (83, .union 1809 71),
  (83, .union 1810 71), (83, .union 1812 71), (131, .union 1816 71), (4, .union 1856 71), (231, .union 1920 71),
  (153, .union 1921 71), (153, .union 1922 71), (32, .union 1923 1561), (27, .union 1924 413), (60, .union 1924 1545),
  (66, .union 1924 1601), (17, .union 1925 71), (15, .union 1925 1566), (32, .union 1926 71), (201, .union 1928 71),
  (89, .union 1929 71), (89, .union 1930 71), (89, .union 1932 71), (201, .union 1936 71), (89, .union 1937 71),
  (89, .union 1938 71), (89, .union 1940 71), (9, .union 1944 23), (30, .union 1944 286), (21, .union 1944 405),
  (27, .union 1944 414), (21, .union 1944 488), (38, .union 1944 1555), (1100, .known 2047), (775, .known 2046),
  (775, .known 2045), (775, .known 2043), (867, .known 2039), (867, .known 2031), (1000, .known 2015),
  (1000, .known 1919), (73, .fixed 67 false), (73, .fixed 69 false), (73, .fixed 70 false), (104, .fixed 73 false),
  (104, .fixed 74 false), (104, .fixed 76 false), (104, .fixed 81 false), (104, .fixed 82 false), (104, .fixed 84 false),
  (135, .fixed 88 false), (126, .fixed 259 false), (126, .fixed 261 false), (126, .fixed 262 false), (157, .fixed 265 false),
  (157, .fixed 266 false), (157, .fixed 268 false), (157, .fixed 273 false), (157, .fixed 274 false), (157, .fixed 276 false),
  (188, .fixed 280 false), (175, .fixed 7 false), (205, .fixed 11 false), (205, .fixed 13 false), (205, .fixed 14 false),
  (205, .fixed 19 false), (205, .fixed 21 false), (205, .fixed 22 false), (236, .fixed 25 false), (236, .fixed 26 false),
  (236, .fixed 28 false), (148, .fixed 97 false), (148, .fixed 98 false), (148, .fixed 100 false), (179, .fixed 104 false),
  (179, .fixed 112 false), (201, .fixed 385 false), (201, .fixed 386 false), (201, .fixed 388 false), (232, .fixed 392 false),
  (232, .fixed 400 false), (25, .fixed 321 false), (25, .fixed 322 false), (25, .fixed 324 false), (55, .fixed 328 false),
  (55, .fixed 336 false), (239, .fixed 1537 false), (239, .fixed 1538 false), (239, .fixed 1540 false), (270, .fixed 1544 false),
  (270, .fixed 1552 false), (100, .fixed 352 false), (100, .fixed 448 false), (138, .fixed 1600 false), (190, .fixed 1792 false),
  (7777, .fixed 71 true)]

def sevenTree8Node9 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix9 :=
  .leaf sevenTree8Combo9 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix9
    sevenTree8Combo9 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node9

end UnionClosedBoundary.FiniteMask
