import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo17 : ShapeLPCombo 11 := [
  (200, .score 0), (179, .score 1), (200, .score 2), (56, .score 3), (56, .score 5),
  (56, .score 6), (56, .score 7), (56, .score 8), (143, .score 9), (705, .union 14 7),
  (592, .union 43 7), (401, .union 45 7), (592, .union 46 7), (592, .union 75 7), (401, .union 77 7),
  (592, .union 78 7), (592, .union 99 7), (401, .union 101 7), (592, .union 102 7), (799, .union 105 7),
  (1889, .union 106 7), (592, .union 139 7), (401, .union 141 7), (592, .union 142 7), (592, .union 163 7),
  (401, .union 165 7), (592, .union 166 7), (1375, .union 170 7), (1313, .union 172 7), (592, .union 195 7),
  (401, .union 197 7), (592, .union 198 7), (990, .union 201 7), (1698, .union 204 7), (1555, .union 225 7),
  (1133, .union 228 7), (784, .union 232 7), (1127, .union 233 7), (751, .union 234 7), (1352, .union 236 7),
  (592, .union 267 7), (401, .union 269 7), (592, .union 270 7), (592, .union 291 7), (401, .union 293 7),
  (592, .union 294 7), (799, .union 297 7), (1889, .union 298 7), (592, .union 323 7), (401, .union 325 7),
  (592, .union 326 7), (799, .union 329 7), (19, .union 329 228), (1889, .union 330 7), (233, .union 332 329),
  (1889, .union 354 7), (799, .union 356 7), (71, .union 356 202), (2691, .union 360 7), (674, .union 361 202),
  (143, .union 362 225), (546, .union 362 228), (29, .union 362 353), (1323, .union 364 7), (592, .union 387 7),
  (401, .union 389 7), (592, .union 390 7), (650, .union 393 7), (1577, .union 394 7), (462, .union 396 7),
  (233, .union 396 393), (1129, .union 417 7), (1559, .union 420 7), (2995, .union 424 7), (1019, .union 428 7),
  (179, .union 449 428), (1074, .union 450 7), (815, .union 450 393), (1614, .union 452 7), (84, .union 452 353),
  (2995, .union 456 7), (803, .union 457 226), (549, .union 457 396), (570, .union 458 7), (923, .union 458 300),
  (546, .union 460 7), (453, .union 460 297), (92, .union 460 458), (2429, .union 480 7), (232, .union 481 202),
  (828, .union 481 356), (291, .union 481 418), (1585, .union 482 7), (815, .union 484 226), (225, .union 484 233),
  (313, .union 484 394), (2937, .union 488 7), (783, .union 489 7), (1059, .union 490 7), (783, .union 492 7),
  (3550, .union 496 7), (81, .union 497 13), (139, .union 497 420), (1066, .union 498 7), (329, .union 498 300),
  (29, .union 498 364), (261, .union 498 460), (97, .union 498 463), (1162, .union 500 353), (3381, .union 504 7),
  (827, .union 505 7), (1145, .union 506 7), (827, .union 508 7), (1598, .union 1537 418), (1520, .union 1538 7),
  (304, .union 1539 7), (1520, .union 1540 449), (78, .union 1540 480), (113, .union 1541 7), (304, .union 1542 360),
  (2607, .union 1544 7), (498, .union 1545 7), (912, .union 1545 202), (97, .union 1548 108), (267, .union 1548 169),
  (345, .union 1548 500), (1874, .union 1568 7), (732, .union 1568 13), (1230, .union 1569 7), (42, .union 1569 425),
  (1601, .union 1570 108), (520, .union 1572 425), (365, .union 1572 497), (2494, .union 1576 7), (213, .union 1576 497),
  (1000, .union 1577 7), (961, .union 1578 11), (171, .union 1578 426), (1000, .union 1580 7), (2607, .union 1600 7),
  (514, .union 1601 170), (896, .union 1601 426), (498, .union 1602 7), (678, .union 1602 361), (790, .union 1604 425),
  (2707, .union 1608 7), (288, .union 1609 7), (1233, .union 1610 7), (266, .union 1612 7), (518, .union 1612 426),
  (2686, .union 1632 7), (22, .union 1632 169), (746, .union 1633 7), (254, .union 1633 1546), (1063, .union 1634 7),
  (2585, .union 1640 7), (367, .union 1641 7), (643, .union 1642 7), (464, .union 1644 7), (2607, .union 1664 7),
  (498, .union 1665 7), (138, .union 1666 1569), (712, .union 1666 1609), (751, .union 1666 1636), (899, .union 1668 105),
  (511, .union 1668 497), (2707, .union 1672 7), (1000, .union 1673 7), (150, .union 1674 7), (171, .union 1674 1634),
  (912, .union 1674 1665), (637, .union 1676 7), (363, .union 1676 232), (2261, .union 1696 7), (446, .union 1696 297),
  (1000, .union 1697 1546), (1233, .union 1698 7), (1000, .union 1700 7), (2585, .union 1704 7), (367, .union 1705 7),
  (643, .union 1706 7), (367, .union 1708 7), (2707, .union 1728 7), (1000, .union 1729 7), (708, .union 1730 201),
  (525, .union 1730 1572), (787, .union 1732 7), (101, .union 1732 226), (112, .union 1732 428), (2585, .union 1736 7),
  (367, .union 1737 7), (643, .union 1738 7), (367, .union 1740 7), (2585, .union 1760 7), (367, .union 1761 7),
  (643, .union 1762 7), (367, .union 1764 7), (2241, .union 1768 7), (2436, .union 1792 7), (171, .union 1792 226),
  (770, .union 1793 7), (640, .union 1793 362), (385, .union 1794 172), (216, .union 1794 1612), (1410, .union 1796 169),
  (101, .union 1799 1578), (2707, .union 1800 7), (773, .union 1801 232), (227, .union 1801 362), (994, .union 1802 7),
  (75, .union 1802 232), (793, .union 1804 7), (42, .union 1804 428), (165, .union 1804 1802), (2451, .union 1824 7),
  (256, .union 1824 14), (810, .union 1825 7), (190, .union 1825 480), (1233, .union 1826 7), (1000, .union 1828 232),
  (2585, .union 1832 7), (367, .union 1833 7), (643, .union 1834 7), (367, .union 1836 7), (2707, .union 1856 7),
  (802, .union 1857 7), (198, .union 1857 497), (985, .union 1858 7), (249, .union 1858 1636), (1000, .union 1860 1794),
  (2585, .union 1864 7), (367, .union 1865 7), (643, .union 1866 7), (367, .union 1868 7), (2585, .union 1888 7),
  (367, .union 1889 7), (643, .union 1890 7), (367, .union 1892 7), (2241, .union 1896 7), (2261, .union 1920 7),
  (446, .union 1920 300), (299, .union 1921 480), (701, .union 1921 1548), (1233, .union 1922 7), (1000, .union 1924 7),
  (2585, .union 1928 7), (367, .union 1929 7), (643, .union 1930 7), (367, .union 1932 7), (2585, .union 1952 7),
  (367, .union 1953 7), (643, .union 1954 7), (367, .union 1956 7), (2241, .union 1960 7), (2585, .union 1984 7),
  (367, .union 1985 7), (643, .union 1986 7), (367, .union 1988 7), (2241, .union 1992 7), (2241, .union 2016 7),
  (224, .union 2024 329), (455, .union 2024 396), (569, .union 2024 417), (425, .union 2024 1602), (1465, .union 2032 332),
  (423, .union 2032 353), (620, .union 2032 1604), (835, .union 2040 234), (422, .union 2040 329), (226, .union 2040 1538),
  (347, .union 2040 1546), (11000, .known 2047), (5804, .known 2046), (6249, .known 2045), (5804, .known 2043),
  (8831, .known 2039), (10000, .known 2031), (961, .fixed 35 false), (813, .fixed 37 false), (961, .fixed 38 false),
  (1822, .fixed 41 false), (1970, .fixed 42 false), (1822, .fixed 44 false), (961, .fixed 67 false), (813, .fixed 69 false),
  (961, .fixed 70 false), (1822, .fixed 73 false), (1970, .fixed 74 false), (1822, .fixed 76 false), (961, .fixed 131 false),
  (813, .fixed 133 false), (961, .fixed 134 false), (1822, .fixed 137 false), (1970, .fixed 138 false), (1822, .fixed 140 false),
  (961, .fixed 259 false), (813, .fixed 261 false), (961, .fixed 262 false), (1822, .fixed 265 false), (1970, .fixed 266 false),
  (1822, .fixed 268 false), (1822, .fixed 97 false), (1970, .fixed 98 false), (1822, .fixed 100 false), (2831, .fixed 104 false),
  (1822, .fixed 161 false), (1970, .fixed 162 false), (1822, .fixed 164 false), (2831, .fixed 168 false), (1822, .fixed 193 false),
  (1970, .fixed 194 false), (1822, .fixed 196 false), (2831, .fixed 200 false), (1822, .fixed 289 false), (1970, .fixed 290 false),
  (1822, .fixed 292 false), (2831, .fixed 296 false), (1822, .fixed 321 false), (1970, .fixed 322 false), (1822, .fixed 324 false),
  (2831, .fixed 328 false), (1822, .fixed 385 false), (1970, .fixed 386 false), (1822, .fixed 388 false), (2831, .fixed 392 false),
  (193440, .fixed 7 true), (2831, .fixed 224 false), (2831, .fixed 352 false), (2831, .fixed 416 false), (2831, .fixed 448 false)]

def fiveTree24Node17 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix17 :=
  .leaf fiveTree24Combo17 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix17
    fiveTree24Combo17 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node17

end UnionClosedBoundary.FiniteMask
