import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo11 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (7, .score 3), (14, .score 5),
  (14, .score 6), (8, .score 7), (8, .score 8), (17, .score 9), (24, .union 78 46),
  (114, .union 103 75), (53, .union 103 78), (10, .union 103 79), (1, .union 135 43), (116, .union 135 103),
  (126, .union 139 103), (158, .union 142 103), (8, .union 167 15), (44, .union 171 103), (23, .union 173 15),
  (21, .union 173 143), (44, .union 174 139), (48, .union 225 103), (40, .union 226 206), (16, .union 228 103),
  (140, .union 263 103), (162, .union 267 103), (8, .union 267 199), (165, .union 269 103), (4, .union 269 228),
  (46, .union 270 228), (114, .union 270 232), (40, .union 301 15), (8, .union 327 141), (40, .union 353 103),
  (19, .union 353 226), (26, .union 356 353), (8, .union 362 228), (12, .union 395 142), (112, .union 397 103),
  (55, .union 417 103), (85, .union 417 354), (103, .union 418 103), (37, .union 418 225), (140, .union 420 103),
  (170, .union 424 103), (16, .union 425 141), (42, .union 425 421), (78, .union 449 428), (4, .union 450 206),
  (78, .union 450 271), (58, .union 450 356), (42, .union 451 203), (21, .union 452 333), (42, .union 453 398),
  (32, .union 454 103), (9, .union 454 270), (170, .union 456 103), (56, .union 457 143), (21, .union 457 391),
  (23, .union 458 333), (44, .union 458 334), (11, .union 458 425), (13, .union 460 103), (8, .union 481 233),
  (44, .union 488 103), (126, .union 496 103), (114, .union 1539 45), (26, .union 1539 103), (4, .union 1539 226),
  (8, .union 1539 482), (98, .union 1541 103), (54, .union 1541 449), (10, .union 1542 47), (114, .union 1542 360),
  (10, .union 1542 364), (4, .union 1542 422), (4, .union 1543 43), (2, .union 1543 203), (9, .union 1543 452),
  (85, .union 1545 39), (97, .union 1545 103), (104, .union 1546 103), (78, .union 1546 426), (48, .union 1547 103),
  (71, .union 1548 71), (88, .union 1548 103), (8, .union 1548 484), (40, .union 1549 1547), (66, .union 1569 103),
  (124, .union 1570 103), (43, .union 1572 103), (8, .union 1572 295), (4, .union 1572 301), (45, .union 1572 460),
  (22, .union 1574 1550), (12, .union 1576 422), (2, .union 1577 362), (10, .union 1578 425), (49, .union 1578 1549),
  (48, .union 1580 103), (54, .union 1601 391), (70, .union 1601 1550), (34, .union 1602 141), (22, .union 1603 135),
  (4, .union 1604 1547), (120, .union 1604 1576), (22, .union 1606 1576), (154, .union 1608 103), (58, .union 1610 1569),
  (58, .union 1612 1609), (66, .union 1632 141), (139, .union 1665 103), (5, .union 1665 1640), (124, .union 1666 103),
  (13, .union 1667 71), (46, .union 1667 141), (31, .union 1667 1632), (101, .union 1668 103), (22, .union 1668 1571),
  (90, .union 1669 1602), (32, .union 1670 480), (22, .union 1670 1573), (35, .union 1670 1665), (209, .union 1672 103),
  (126, .union 1673 103), (108, .union 1674 103), (11, .union 1674 228), (8, .union 1674 1543), (126, .union 1676 103),
  (16, .union 1696 15), (26, .union 1696 103), (109, .union 1696 452), (56, .union 1697 15), (10, .union 1698 361),
  (26, .union 1698 422), (20, .union 1698 460), (8, .union 1700 449), (22, .union 1700 1605), (92, .union 1704 103),
  (152, .union 1728 103), (13, .union 1730 226), (56, .union 1732 1729), (92, .union 1736 103), (9, .union 1760 226),
  (14, .union 1760 1542), (180, .union 1793 103), (114, .union 1794 77), (44, .union 1794 299), (70, .union 1795 398),
  (20, .union 1795 1640), (180, .union 1796 103), (90, .union 1797 103), (90, .union 1798 103), (209, .union 1800 103),
  (126, .union 1801 103), (108, .union 1802 103), (18, .union 1802 331), (126, .union 1804 103), (38, .union 1824 78),
  (3, .union 1824 103), (78, .union 1824 395), (33, .union 1824 1543), (42, .union 1825 419), (14, .union 1825 1548),
  (56, .union 1826 1577), (10, .union 1828 234), (10, .union 1828 236), (4, .union 1828 302), (11, .union 1828 1580),
  (21, .union 1828 1794), (92, .union 1832 103), (109, .union 1856 43), (43, .union 1856 1730), (56, .union 1857 1668),
  (2, .union 1858 233), (26, .union 1858 331), (4, .union 1858 1549), (24, .union 1858 1572), (56, .union 1860 1666),
  (92, .union 1864 103), (22, .union 1888 395), (207, .union 1920 103), (124, .union 1921 103), (124, .union 1922 103),
  (124, .union 1924 103), (91, .union 1928 46), (44, .union 1928 205), (25, .union 1928 1700), (40, .union 1929 480),
  (40, .union 1930 480), (40, .union 1932 302), (90, .union 1952 103), (90, .union 1984 103), (1100, .known 2047),
  (774, .known 2046), (774, .known 2045), (774, .known 2043), (843, .known 2039), (1000, .known 2031),
  (152, .fixed 35 false), (152, .fixed 37 false), (152, .fixed 38 false), (175, .fixed 41 false), (175, .fixed 42 false),
  (175, .fixed 44 false), (152, .fixed 67 false), (152, .fixed 69 false), (152, .fixed 70 false), (175, .fixed 73 false),
  (175, .fixed 74 false), (175, .fixed 76 false), (195, .fixed 131 false), (195, .fixed 133 false), (195, .fixed 134 false),
  (218, .fixed 137 false), (218, .fixed 138 false), (218, .fixed 140 false), (195, .fixed 259 false), (195, .fixed 261 false),
  (195, .fixed 262 false), (218, .fixed 265 false), (218, .fixed 266 false), (218, .fixed 268 false), (131, .fixed 97 false),
  (131, .fixed 98 false), (131, .fixed 100 false), (154, .fixed 104 false), (174, .fixed 161 false), (174, .fixed 162 false),
  (174, .fixed 164 false), (197, .fixed 168 false), (174, .fixed 193 false), (174, .fixed 194 false), (174, .fixed 196 false),
  (197, .fixed 200 false), (174, .fixed 289 false), (174, .fixed 290 false), (174, .fixed 292 false), (197, .fixed 296 false),
  (174, .fixed 321 false), (174, .fixed 322 false), (174, .fixed 324 false), (197, .fixed 328 false), (217, .fixed 385 false),
  (217, .fixed 386 false), (217, .fixed 388 false), (240, .fixed 392 false), (174, .fixed 7 false), (197, .fixed 11 false),
  (197, .fixed 13 false), (197, .fixed 14 false), (205, .fixed 1537 false), (205, .fixed 1538 false), (205, .fixed 1540 false),
  (228, .fixed 1544 false), (152, .fixed 224 false), (152, .fixed 352 false), (195, .fixed 416 false), (195, .fixed 448 false),
  (183, .fixed 1568 false), (183, .fixed 1600 false), (226, .fixed 1664 false), (226, .fixed 1792 false), (57, .fixed 99 false),
  (57, .fixed 101 false), (57, .fixed 102 false), (87, .fixed 105 false), (87, .fixed 106 false), (87, .fixed 108 false),
  (112, .fixed 163 false), (112, .fixed 165 false), (112, .fixed 166 false), (142, .fixed 169 false), (142, .fixed 170 false),
  (142, .fixed 172 false), (112, .fixed 195 false), (112, .fixed 197 false), (112, .fixed 198 false), (142, .fixed 201 false),
  (142, .fixed 202 false), (142, .fixed 204 false), (112, .fixed 291 false), (112, .fixed 293 false), (112, .fixed 294 false),
  (142, .fixed 297 false), (142, .fixed 298 false), (142, .fixed 300 false), (112, .fixed 323 false), (112, .fixed 325 false),
  (112, .fixed 326 false), (142, .fixed 329 false), (142, .fixed 330 false), (142, .fixed 332 false), (168, .fixed 387 false),
  (168, .fixed 389 false), (168, .fixed 390 false), (197, .fixed 393 false), (197, .fixed 394 false), (197, .fixed 396 false),
  (6463, .fixed 103 true)]

def fiveTree24Node11 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix11 :=
  .leaf fiveTree24Combo11 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix11
    fiveTree24Combo11 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node11

end UnionClosedBoundary.FiniteMask
