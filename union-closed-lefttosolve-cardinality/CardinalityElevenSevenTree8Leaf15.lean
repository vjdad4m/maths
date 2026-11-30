import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo15 : ShapeLPCombo 11 := [
  (148, .score 0), (148, .score 1), (148, .score 2), (53, .score 3), (55, .score 4),
  (165, .score 6), (165, .score 8), (117, .score 9), (367, .union 75 7), (367, .union 77 7),
  (367, .union 78 7), (354, .union 83 7), (597, .union 85 7), (354, .union 86 7), (436, .union 89 7),
  (263, .union 89 21), (945, .union 90 7), (263, .union 90 11), (945, .union 92 7), (263, .union 92 26),
  (705, .union 99 7), (402, .union 101 25), (402, .union 104 19), (1195, .union 105 7), (102, .union 106 28),
  (420, .union 108 7), (1635, .union 112 7), (25, .union 112 30), (2540, .union 120 7), (192, .union 122 7),
  (29, .union 124 7), (275, .union 124 14), (367, .union 267 7), (367, .union 269 7), (367, .union 270 7),
  (354, .union 275 7), (354, .union 277 7), (354, .union 278 7), (827, .union 281 7), (682, .union 282 7),
  (263, .union 282 22), (263, .union 282 25), (817, .union 284 7), (263, .union 284 13), (647, .union 321 7),
  (647, .union 322 7), (647, .union 324 7), (1311, .union 328 7), (210, .union 329 7), (210, .union 330 7),
  (210, .union 332 7), (1301, .union 336 7), (197, .union 337 7), (197, .union 338 7), (197, .union 340 7),
  (1051, .union 344 7), (1683, .union 352 7), (689, .union 353 7), (15, .union 354 7), (525, .union 354 15),
  (149, .union 354 19), (689, .union 356 7), (1542, .union 360 7), (146, .union 361 7), (146, .union 362 7),
  (1529, .union 368 7), (130, .union 370 7), (130, .union 372 7), (1173, .union 376 7), (80, .union 385 98),
  (1071, .union 386 97), (402, .union 387 25), (134, .union 388 30), (540, .union 388 97), (705, .union 390 7),
  (1107, .union 394 7), (723, .union 396 112), (171, .union 397 7), (338, .union 398 7), (1605, .union 400 104),
  (68, .union 401 28), (1312, .union 402 7), (286, .union 402 113), (334, .union 404 25), (286, .union 404 114),
  (322, .union 405 7), (2460, .union 408 7), (80, .union 408 124), (300, .union 410 7), (268, .union 410 28),
  (1683, .union 448 7), (527, .union 449 7), (162, .union 449 21), (177, .union 450 7), (512, .union 450 23),
  (689, .union 452 7), (1542, .union 456 7), (146, .union 457 7), (146, .union 458 7), (146, .union 460 7),
  (1529, .union 464 7), (130, .union 465 7), (130, .union 466 7), (130, .union 468 7), (1173, .union 472 7),
  (2021, .union 480 7), (731, .union 481 7), (143, .union 482 7), (588, .union 482 11), (731, .union 484 7),
  (1774, .union 488 7), (1758, .union 496 7), (2900, .union 504 7), (523, .union 1537 98), (415, .union 1537 386),
  (523, .union 1537 388), (684, .union 1537 410), (523, .union 1538 388), (977, .union 1538 396), (645, .union 1538 412),
  (1174, .union 1539 122), (108, .union 1539 387), (194, .union 1540 97), (523, .union 1540 98), (760, .union 1540 106),
  (338, .union 1540 110), (112, .union 1540 113), (217, .union 1540 406), (282, .union 1541 89), (328, .union 1541 100),
  (504, .union 1541 105), (167, .union 1541 397), (956, .union 1542 124), (326, .union 1542 392), (2160, .union 1544 7),
  (232, .union 1544 107), (338, .union 1544 109), (77, .union 1544 113), (141, .union 1545 99), (441, .union 1545 100),
  (838, .union 1545 106), (106, .union 1545 107), (177, .union 1545 115), (320, .union 1545 386), (113, .union 1545 410),
  (322, .union 1546 118), (1158, .union 1546 393), (149, .union 1546 403), (506, .union 1546 409), (870, .union 1547 7),
  (77, .union 1548 112), (747, .union 1548 114), (846, .union 1548 389), (465, .union 1548 393), (26, .union 1549 124),
  (128, .union 1549 284), (629, .union 1549 401), (88, .union 1549 402), (839, .union 1550 404), (31, .union 1550 406),
  (227, .union 1551 89), (1687, .union 1551 116), (130, .union 1551 117), (1006, .union 1552 7), (444, .union 1552 101),
  (846, .union 1552 102), (88, .union 1552 117), (336, .union 1552 387), (77, .union 1552 394), (525, .union 1553 100),
  (1279, .union 1553 108), (145, .union 1553 115), (173, .union 1553 403), (77, .union 1554 104), (674, .union 1554 113),
  (381, .union 1554 281), (990, .union 1554 401), (516, .union 1555 394), (338, .union 1555 395), (653, .union 1556 114),
  (103, .union 1556 117), (1365, .union 1556 121), (854, .union 1557 400), (854, .union 1558 392), (2975, .union 1560 7),
  (1820, .union 1561 7), (77, .union 1561 393), (1534, .union 1562 7), (364, .union 1562 409), (227, .union 1563 404),
  (1327, .union 1564 7), (74, .union 1564 406), (496, .union 1564 409), (227, .union 1565 412), (86, .union 1566 388),
  (141, .union 1566 390), (680, .union 1567 98), (511, .union 1567 100), (386, .union 1567 104), (538, .union 1567 113),
  (1725, .union 1567 385), (1289, .union 1567 392), (493, .union 1567 412), (198, .union 1600 7), (1098, .union 1600 13),
  (726, .union 1600 14), (248, .union 1601 21), (876, .union 1601 28), (1124, .union 1602 7), (1124, .union 1604 7),
  (1978, .union 1608 7), (678, .union 1609 7), (678, .union 1610 7), (364, .union 1612 7), (314, .union 1612 25),
  (1965, .union 1616 7), (662, .union 1617 7), (662, .union 1618 7), (431, .union 1620 7), (231, .union 1620 29),
  (1705, .union 1624 7), (2077, .union 1632 7), (379, .union 1632 14), (161, .union 1633 11), (195, .union 1633 13),
  (681, .union 1633 19), (227, .union 1633 21), (123, .union 1634 7), (1140, .union 1634 27), (700, .union 1636 7),
  (563, .union 1636 26), (2306, .union 1640 7), (531, .union 1641 7), (179, .union 1641 27), (710, .union 1642 7),
  (710, .union 1644 7), (2290, .union 1648 7), (691, .union 1649 7), (691, .union 1650 7), (609, .union 1652 7),
  (82, .union 1652 30), (1924, .union 1656 7), (2022, .union 1792 7), (425, .union 1793 7), (693, .union 1793 26),
  (6, .union 1793 29), (1124, .union 1794 30), (1124, .union 1796 29), (1978, .union 1800 7), (364, .union 1801 7),
  (314, .union 1801 19), (678, .union 1802 7), (678, .union 1804 7), (1965, .union 1808 7), (431, .union 1809 7),
  (231, .union 1809 26), (662, .union 1810 7), (662, .union 1812 7), (1705, .union 1816 7), (967, .union 1856 7),
  (486, .union 1864 7), (470, .union 1872 7), (1071, .union 1888 7), (483, .union 1896 7), (464, .union 1904 7),
  (2456, .union 1920 7), (444, .union 1921 7), (819, .union 1921 28), (1263, .union 1922 22), (645, .union 1924 21),
  (495, .union 1924 25), (46, .union 1924 27), (77, .union 1924 28), (2306, .union 1928 7), (710, .union 1929 7),
  (535, .union 1930 7), (175, .union 1930 14), (706, .union 1932 7), (4, .union 1932 29), (2290, .union 1936 7),
  (691, .union 1937 7), (691, .union 1938 7), (609, .union 1940 7), (63, .union 1940 11), (19, .union 1940 22),
  (1924, .union 1944 7), (1071, .union 1984 7), (483, .union 1992 7), (464, .union 2000 7), (1175, .union 2016 7),
  (481, .union 2024 11), (459, .union 2032 26), (11000, .known 2047), (6892, .known 2046), (6892, .known 2045),
  (6892, .known 2043), (8883, .known 2039), (8853, .known 2031), (10000, .known 2015), (10000, .known 1919),
  (769, .fixed 67 false), (769, .fixed 69 false), (769, .fixed 70 false), (1433, .fixed 73 false), (1433, .fixed 74 false),
  (1433, .fixed 76 false), (1423, .fixed 81 false), (1423, .fixed 82 false), (1423, .fixed 84 false), (2087, .fixed 88 false),
  (769, .fixed 259 false), (769, .fixed 261 false), (769, .fixed 262 false), (1433, .fixed 265 false), (1433, .fixed 266 false),
  (1433, .fixed 268 false), (1423, .fixed 273 false), (1423, .fixed 274 false), (1423, .fixed 276 false), (2087, .fixed 280 false),
  (123365, .fixed 7 true)]

def sevenTree8Node15 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix15 :=
  .leaf sevenTree8Combo15 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix15
    sevenTree8Combo15 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node15

end UnionClosedBoundary.FiniteMask
