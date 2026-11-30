import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo14 : ShapeLPCombo 11 := [
  (5, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (20, .score 5),
  (20, .score 6), (20, .score 7), (6, .score 8), (15, .score 9), (31, .union 71 43),
  (34, .union 75 39), (13, .union 135 45), (52, .union 141 39), (9, .union 206 141), (294, .union 224 15),
  (120, .union 224 43), (179, .union 224 45), (125, .union 224 46), (95, .union 224 71), (95, .union 224 77),
  (59, .union 224 78), (80, .union 224 79), (48, .union 224 99), (48, .union 224 101), (56, .union 224 102),
  (48, .union 224 105), (56, .union 224 106), (56, .union 224 108), (179, .union 224 135), (154, .union 224 139),
  (78, .union 224 142), (14, .union 224 143), (48, .union 224 163), (48, .union 224 165), (56, .union 224 166),
  (48, .union 224 169), (56, .union 224 170), (56, .union 224 172), (48, .union 224 195), (48, .union 224 197),
  (56, .union 224 198), (48, .union 224 201), (56, .union 224 202), (56, .union 224 204), (322, .union 263 224),
  (322, .union 267 224), (322, .union 269 224), (289, .union 270 224), (335, .union 271 224), (40, .union 291 79),
  (34, .union 293 224), (80, .union 294 224), (38, .union 295 139), (178, .union 297 224), (37, .union 298 143),
  (78, .union 299 224), (49, .union 301 71), (54, .union 301 77), (56, .union 301 79), (13, .union 302 78),
  (66, .union 302 142), (2, .union 302 224), (117, .union 323 224), (43, .union 323 298), (160, .union 325 224),
  (18, .union 325 293), (138, .union 326 224), (39, .union 326 293), (91, .union 327 224), (117, .union 329 224),
  (32, .union 329 300), (168, .union 330 224), (43, .union 331 298), (116, .union 332 224), (62, .union 332 298),
  (23, .union 333 224), (27, .union 334 293), (18, .union 352 323), (8, .union 352 326), (47, .union 352 327),
  (33, .union 353 224), (41, .union 354 224), (41, .union 356 224), (41, .union 360 224), (178, .union 387 224),
  (160, .union 389 224), (18, .union 389 293), (156, .union 390 224), (8, .union 390 294), (21, .union 390 327),
  (70, .union 391 334), (97, .union 393 294), (81, .union 393 300), (178, .union 394 224), (7, .union 394 332),
  (86, .union 395 75), (59, .union 395 78), (13, .union 395 224), (9, .union 396 174), (168, .union 396 224),
  (8, .union 396 300), (68, .union 397 224), (28, .union 397 329), (109, .union 398 224), (73, .union 416 224),
  (33, .union 417 224), (41, .union 418 224), (41, .union 420 224), (41, .union 424 224), (42, .union 448 15),
  (30, .union 448 224), (33, .union 449 224), (41, .union 450 270), (41, .union 452 224), (41, .union 456 224),
  (59, .union 485 334), (91, .union 486 331), (63, .union 490 397), (281, .union 1539 224), (281, .union 1541 224),
  (289, .union 1542 224), (285, .union 1543 224), (281, .union 1545 224), (289, .union 1546 224), (285, .union 1547 224),
  (289, .union 1548 224), (285, .union 1549 224), (294, .union 1550 224), (271, .union 1551 224), (154, .union 1568 224),
  (137, .union 1569 224), (69, .union 1570 78), (54, .union 1570 224), (80, .union 1571 224), (28, .union 1571 333),
  (17, .union 1572 71), (54, .union 1572 224), (92, .union 1573 224), (56, .union 1574 141), (62, .union 1574 224),
  (63, .union 1575 224), (72, .union 1576 75), (18, .union 1576 143), (54, .union 1576 224), (108, .union 1577 224),
  (118, .union 1578 224), (63, .union 1579 224), (118, .union 1580 224), (63, .union 1581 224), (74, .union 1582 224),
  (36, .union 1600 47), (81, .union 1600 224), (56, .union 1601 142), (81, .union 1601 224), (144, .union 1602 224),
  (12, .union 1603 224), (73, .union 1603 1572), (144, .union 1604 224), (39, .union 1605 295), (70, .union 1605 299),
  (118, .union 1606 224), (63, .union 1607 224), (144, .union 1608 224), (87, .union 1609 302), (21, .union 1609 1570),
  (24, .union 1610 331), (11, .union 1610 334), (82, .union 1610 391), (63, .union 1611 224), (62, .union 1612 224),
  (6, .union 1612 391), (63, .union 1613 224), (74, .union 1614 224), (77, .union 1664 47), (137, .union 1665 224),
  (144, .union 1666 224), (108, .union 1667 224), (144, .union 1668 224), (108, .union 1669 224), (55, .union 1670 46),
  (63, .union 1670 47), (63, .union 1671 224), (144, .union 1672 224), (17, .union 1673 43), (92, .union 1673 224),
  (25, .union 1674 43), (62, .union 1674 224), (31, .union 1674 300), (63, .union 1675 224), (106, .union 1676 39),
  (11, .union 1676 299), (63, .union 1677 224), (74, .union 1678 224), (255, .union 1792 224), (234, .union 1793 224),
  (33, .union 1793 300), (274, .union 1794 224), (267, .union 1795 224), (274, .union 1796 224), (267, .union 1797 224),
  (276, .union 1798 224), (250, .union 1799 224), (274, .union 1800 224), (267, .union 1801 224), (276, .union 1802 224),
  (250, .union 1803 224), (276, .union 1804 224), (250, .union 1805 224), (261, .union 1806 224), (108, .union 1807 143),
  (108, .union 1807 333), (1, .union 1807 448), (17, .union 1824 330), (36, .union 1824 1600), (76, .union 1824 1664),
  (91, .union 1825 224), (9, .union 1826 110), (46, .union 1826 224), (17, .union 1826 1573), (40, .union 1827 77),
  (1, .union 1827 141), (74, .union 1828 141), (19, .union 1828 224), (8, .union 1828 291), (42, .union 1829 224),
  (53, .union 1830 224), (100, .union 1832 224), (42, .union 1833 293), (3, .union 1834 77), (50, .union 1834 1612),
  (53, .union 1836 224), (50, .union 1837 224), (130, .union 1856 291), (91, .union 1857 224), (100, .union 1858 224),
  (42, .union 1859 224), (100, .union 1860 224), (18, .union 1861 398), (24, .union 1861 1603), (53, .union 1862 224),
  (100, .union 1864 224), (42, .union 1865 398), (53, .union 1866 224), (53, .union 1868 224), (20, .union 1920 46),
  (110, .union 1920 224), (91, .union 1921 224), (72, .union 1922 224), (28, .union 1922 1826), (42, .union 1923 224),
  (100, .union 1924 224), (42, .union 1925 224), (53, .union 1926 224), (19, .union 1928 224), (81, .union 1928 295),
  (42, .union 1929 224), (53, .union 1930 224), (53, .union 1932 224), (1100, .known 2047), (891, .known 2046),
  (909, .known 2045), (909, .known 2043), (909, .known 2039), (1000, .known 2031), (191, .fixed 35 false),
  (191, .fixed 37 false), (197, .fixed 38 false), (191, .fixed 41 false), (197, .fixed 42 false), (197, .fixed 44 false),
  (191, .fixed 67 false), (191, .fixed 69 false), (197, .fixed 70 false), (191, .fixed 73 false), (197, .fixed 74 false),
  (197, .fixed 76 false), (191, .fixed 131 false), (191, .fixed 133 false), (197, .fixed 134 false), (191, .fixed 137 false),
  (197, .fixed 138 false), (197, .fixed 140 false), (292, .fixed 259 false), (292, .fixed 261 false), (298, .fixed 262 false),
  (292, .fixed 265 false), (298, .fixed 266 false), (298, .fixed 268 false), (79, .fixed 97 false), (85, .fixed 98 false),
  (85, .fixed 100 false), (85, .fixed 104 false), (79, .fixed 161 false), (85, .fixed 162 false), (85, .fixed 164 false),
  (85, .fixed 168 false), (79, .fixed 193 false), (85, .fixed 194 false), (85, .fixed 196 false), (85, .fixed 200 false),
  (180, .fixed 289 false), (186, .fixed 290 false), (186, .fixed 292 false), (186, .fixed 296 false), (180, .fixed 321 false),
  (186, .fixed 322 false), (186, .fixed 324 false), (186, .fixed 328 false), (180, .fixed 385 false), (186, .fixed 386 false),
  (186, .fixed 388 false), (186, .fixed 392 false), (303, .fixed 7 false), (303, .fixed 11 false), (303, .fixed 13 false),
  (309, .fixed 14 false), (260, .fixed 1537 false), (266, .fixed 1538 false), (266, .fixed 1540 false), (266, .fixed 1544 false),
  (19236, .fixed 224 true)]

def fiveTree24Node14 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix14 :=
  .leaf fiveTree24Combo14 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix14
    fiveTree24Combo14 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node14

end UnionClosedBoundary.FiniteMask
