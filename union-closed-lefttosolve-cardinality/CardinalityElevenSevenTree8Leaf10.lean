import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo10 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (31, .score 6), (16, .score 8), (15, .score 9), (17, .union 263 71), (17, .union 263 78),
  (15, .union 263 90), (17, .union 263 92), (85, .union 263 114), (10, .union 271 110), (10, .union 271 118),
  (10, .union 271 122), (10, .union 271 124), (8, .union 410 29), (95, .union 1539 29), (20, .union 1539 283),
  (89, .union 1539 285), (6, .union 1539 356), (2, .union 1541 90), (82, .union 1541 99), (10, .union 1541 103),
  (47, .union 1541 120), (10, .union 1541 121), (14, .union 1541 279), (2, .union 1541 285), (48, .union 1541 408),
  (56, .union 1542 101), (173, .union 1542 409), (17, .union 1545 85), (17, .union 1545 86), (3, .union 1545 99),
  (85, .union 1545 106), (10, .union 1545 107), (1, .union 1545 113), (10, .union 1545 115), (76, .union 1545 279),
  (22, .union 1546 283), (8, .union 1546 410), (109, .union 1546 412), (6, .union 1546 449), (6, .union 1546 450),
  (6, .union 1546 456), (73, .union 1546 480), (17, .union 1548 83), (17, .union 1548 89), (28, .union 1548 101),
  (85, .union 1548 102), (38, .union 1548 120), (6, .union 1548 368), (8, .union 1548 412), (6, .union 1548 452),
  (17, .union 1553 77), (49, .union 1553 283), (8, .union 1553 408), (143, .union 1553 410), (85, .union 1554 108),
  (85, .union 1554 116), (10, .union 1554 117), (6, .union 1554 360), (34, .union 1554 412), (17, .union 1556 75),
  (85, .union 1556 105), (10, .union 1556 109), (84, .union 1556 113), (6, .union 1560 353), (6, .union 1560 354),
  (163, .union 1560 408), (6, .union 1560 464), (16, .union 1567 271), (90, .union 1567 286), (229, .union 1600 15),
  (229, .union 1600 23), (229, .union 1600 27), (229, .union 1600 30), (187, .union 1600 31), (151, .union 1600 267),
  (151, .union 1600 269), (151, .union 1600 270), (151, .union 1600 275), (151, .union 1600 277), (151, .union 1600 278),
  (151, .union 1600 281), (151, .union 1600 282), (151, .union 1600 284), (218, .union 1600 387), (218, .union 1600 389),
  (218, .union 1600 390), (173, .union 1600 391), (218, .union 1600 393), (218, .union 1600 394), (173, .union 1600 395),
  (218, .union 1600 396), (173, .union 1600 397), (173, .union 1600 398), (98, .union 1600 399), (218, .union 1600 401),
  (218, .union 1600 402), (173, .union 1600 403), (218, .union 1600 404), (173, .union 1600 405), (173, .union 1600 406),
  (98, .union 1600 407), (98, .union 1600 411), (187, .union 1600 1543), (187, .union 1600 1547), (187, .union 1600 1549),
  (187, .union 1600 1550), (114, .union 1600 1551), (187, .union 1600 1555), (187, .union 1600 1557), (187, .union 1600 1558),
  (114, .union 1600 1559), (187, .union 1600 1561), (187, .union 1600 1562), (114, .union 1600 1563), (187, .union 1600 1564),
  (114, .union 1600 1565), (114, .union 1600 1566), (6, .union 1601 1560), (2, .union 1602 1545), (6, .union 1602 1548),
  (6, .union 1602 1553), (2, .union 1602 1556), (6, .union 1604 1539), (6, .union 1604 1553), (4, .union 1604 1554),
  (4, .union 1608 1539), (6, .union 1608 1541), (6, .union 1608 1554), (48, .union 1632 29), (15, .union 1632 410),
  (22, .union 1632 412), (10, .union 1633 1548), (10, .union 1634 1548), (10, .union 1636 1545), (10, .union 1640 1541),
  (10, .union 1648 1539), (79, .union 1792 29), (32, .union 1792 1556), (43, .union 1792 1560), (11, .union 1792 1601),
  (17, .union 1792 1616), (151, .union 1793 1600), (151, .union 1794 1600), (90, .union 1795 1600), (151, .union 1796 1600),
  (90, .union 1797 1600), (90, .union 1798 1600), (151, .union 1800 1600), (90, .union 1801 1600), (90, .union 1802 1600),
  (90, .union 1804 1600), (151, .union 1808 1600), (90, .union 1809 1600), (90, .union 1810 1600), (123, .union 1812 1600),
  (133, .union 1816 1600), (36, .union 1920 271), (95, .union 1920 413), (87, .union 1920 1600), (173, .union 1921 1600),
  (173, .union 1922 1600), (2, .union 1923 413), (95, .union 1923 1600), (173, .union 1924 1600), (98, .union 1925 414),
  (98, .union 1926 1600), (173, .union 1928 1600), (98, .union 1929 1600), (98, .union 1930 1600), (98, .union 1932 1600),
  (173, .union 1936 1600), (98, .union 1937 1600), (98, .union 1938 1600), (98, .union 1940 1600), (261, .union 1944 1600),
  (1100, .known 2047), (842, .known 2046), (842, .known 2045), (842, .known 2043), (842, .known 2039),
  (842, .known 2031), (1000, .known 2015), (1000, .known 1919), (77, .fixed 67 false), (77, .fixed 69 false),
  (77, .fixed 70 false), (77, .fixed 73 false), (77, .fixed 74 false), (77, .fixed 76 false), (77, .fixed 81 false),
  (77, .fixed 82 false), (77, .fixed 84 false), (77, .fixed 88 false), (181, .fixed 259 false), (181, .fixed 261 false),
  (181, .fixed 262 false), (181, .fixed 265 false), (181, .fixed 266 false), (181, .fixed 268 false), (181, .fixed 273 false),
  (181, .fixed 274 false), (181, .fixed 276 false), (181, .fixed 280 false), (242, .fixed 7 false), (242, .fixed 11 false),
  (242, .fixed 13 false), (242, .fixed 14 false), (242, .fixed 19 false), (242, .fixed 21 false), (242, .fixed 22 false),
  (242, .fixed 25 false), (242, .fixed 26 false), (242, .fixed 28 false), (130, .fixed 97 false), (130, .fixed 98 false),
  (130, .fixed 100 false), (130, .fixed 104 false), (130, .fixed 112 false), (234, .fixed 385 false), (234, .fixed 386 false),
  (234, .fixed 388 false), (234, .fixed 392 false), (234, .fixed 400 false), (16, .fixed 321 false), (16, .fixed 322 false),
  (16, .fixed 324 false), (16, .fixed 328 false), (16, .fixed 336 false), (242, .fixed 1537 false), (242, .fixed 1538 false),
  (242, .fixed 1540 false), (242, .fixed 1544 false), (242, .fixed 1552 false), (68, .fixed 352 false), (68, .fixed 448 false),
  (12011, .fixed 1600 true)]

def sevenTree8Node10 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix10 :=
  .leaf sevenTree8Combo10 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix10
    sevenTree8Combo10 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node10

end UnionClosedBoundary.FiniteMask
