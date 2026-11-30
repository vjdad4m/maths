import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo13 : ShapeLPCombo 11 := [
  (16, .score 0), (7, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (11, .score 7), (10, .score 8), (23, .score 9), (42, .union 47 31),
  (26, .union 53 43), (34, .union 55 15), (43, .union 55 43), (36, .union 59 31), (42, .union 59 39),
  (108, .union 1537 23), (16, .union 1537 27), (77, .union 1537 29), (217, .union 1537 30), (87, .union 1537 45),
  (217, .union 1537 46), (36, .union 1537 47), (108, .union 1537 51), (114, .union 1537 53), (217, .union 1537 54),
  (28, .union 1537 57), (217, .union 1537 58), (212, .union 1537 60), (48, .union 1537 61), (166, .union 1537 62),
  (201, .union 1537 63), (114, .union 1537 135), (99, .union 1537 139), (109, .union 1537 141), (186, .union 1537 142),
  (40, .union 1537 143), (114, .union 1537 147), (109, .union 1537 149), (186, .union 1537 150), (40, .union 1537 151),
  (109, .union 1537 153), (186, .union 1537 154), (40, .union 1537 155), (181, .union 1537 156), (35, .union 1537 157),
  (128, .union 1537 158), (114, .union 1537 163), (109, .union 1537 165), (186, .union 1537 166), (40, .union 1537 167),
  (109, .union 1537 169), (186, .union 1537 170), (40, .union 1537 171), (181, .union 1537 172), (35, .union 1537 173),
  (128, .union 1537 174), (109, .union 1537 177), (186, .union 1537 178), (40, .union 1537 179), (181, .union 1537 180),
  (35, .union 1537 181), (128, .union 1537 182), (181, .union 1537 184), (35, .union 1537 185), (128, .union 1537 186),
  (123, .union 1537 188), (74, .union 1537 263), (74, .union 1537 267), (87, .union 1537 269), (195, .union 1537 270),
  (51, .union 1537 271), (123, .union 1537 275), (87, .union 1537 277), (195, .union 1537 278), (51, .union 1537 279),
  (118, .union 1537 281), (195, .union 1537 282), (51, .union 1537 283), (190, .union 1537 284), (45, .union 1537 285),
  (139, .union 1537 286), (102, .union 1537 291), (118, .union 1537 293), (195, .union 1537 294), (51, .union 1537 295),
  (118, .union 1537 297), (195, .union 1537 298), (51, .union 1537 299), (190, .union 1537 300), (45, .union 1537 301),
  (139, .union 1537 302), (87, .union 1537 305), (195, .union 1537 306), (51, .union 1537 307), (190, .union 1537 308),
  (45, .union 1537 309), (139, .union 1537 310), (190, .union 1537 312), (45, .union 1537 313), (139, .union 1537 314),
  (133, .union 1537 316), (92, .union 1537 387), (87, .union 1537 389), (164, .union 1537 390), (13, .union 1537 391),
  (87, .union 1537 393), (164, .union 1537 394), (159, .union 1537 396), (101, .union 1537 398), (87, .union 1537 401),
  (164, .union 1537 402), (159, .union 1537 404), (101, .union 1537 406), (159, .union 1537 408), (101, .union 1537 410),
  (96, .union 1537 412), (87, .union 1537 417), (164, .union 1537 418), (13, .union 1537 419), (159, .union 1537 420),
  (101, .union 1537 422), (159, .union 1537 424), (101, .union 1537 426), (96, .union 1537 428), (159, .union 1537 432),
  (101, .union 1537 434), (96, .union 1537 436), (96, .union 1537 440), (146, .union 1537 448), (76, .union 1537 449),
  (220, .union 1537 450), (228, .union 1537 452), (189, .union 1537 454), (132, .union 1537 456), (96, .union 1537 457),
  (189, .union 1537 458), (184, .union 1537 460), (111, .union 1537 462), (228, .union 1537 464), (189, .union 1537 466),
  (184, .union 1537 468), (184, .union 1537 472), (132, .union 1537 480), (96, .union 1537 481), (189, .union 1537 482),
  (184, .union 1537 484), (184, .union 1537 488), (111, .union 1537 490), (184, .union 1537 496), (41, .union 1538 39),
  (96, .union 1538 453), (31, .union 1540 305), (100, .union 1540 480), (17, .union 1542 57), (12, .union 1544 23),
  (21, .union 1544 291), (16, .union 1544 450), (101, .union 1544 451), (16, .union 1545 23), (12, .union 1546 61),
  (15, .union 1552 139), (44, .union 1552 263), (23, .union 1552 267), (24, .union 1554 269), (81, .union 1556 448),
  (6, .union 1558 45), (84, .union 1560 449), (4, .union 1560 464), (38, .union 1560 1541), (4, .union 1560 1542),
  (4, .union 1560 1543), (92, .union 1562 1537), (14, .union 1564 39), (4, .union 1564 1555), (4, .union 1568 452),
  (81, .union 1568 456), (96, .union 1568 465), (4, .union 1568 1547), (23, .union 1569 267), (31, .union 1570 277),
  (21, .union 1570 448), (18, .union 1572 456), (67, .union 1572 1539), (36, .union 1574 1553), (104, .union 1578 1537),
  (28, .union 1580 1537), (59, .union 1580 1554), (36, .union 1584 43), (4, .union 1584 263), (2, .union 1584 267),
  (7, .union 1584 269), (13, .union 1588 1537), (73, .union 1588 1546), (12, .union 1589 1546), (87, .union 1592 1537),
  (62, .union 1664 27), (63, .union 1664 29), (36, .union 1664 51), (49, .union 1665 15), (39, .union 1666 43),
  (27, .union 1666 1553), (12, .union 1666 1556), (48, .union 1666 1584), (7, .union 1668 15), (48, .union 1668 1546),
  (41, .union 1668 1574), (25, .union 1668 1576), (38, .union 1670 1537), (17, .union 1670 1545), (46, .union 1672 1554),
  (55, .union 1672 1584), (21, .union 1672 1586), (53, .union 1674 1537), (2, .union 1674 1552), (49, .union 1676 1537),
  (19, .union 1680 39), (23, .union 1680 1542), (55, .union 1680 1548), (24, .union 1680 1550), (13, .union 1682 1540),
  (42, .union 1682 1541), (49, .union 1684 1537), (49, .union 1688 1537), (27, .union 1696 27), (95, .union 1696 57),
  (38, .union 1698 1537), (7, .union 1698 1540), (10, .union 1698 1545), (49, .union 1700 1537), (49, .union 1704 1537),
  (9, .union 1712 23), (40, .union 1712 27), (68, .union 1792 1564), (28, .union 1792 1569), (72, .union 1792 1586),
  (43, .union 1793 45), (15, .union 1793 1574), (4, .union 1794 45), (12, .union 1794 61), (25, .union 1794 1548),
  (17, .union 1794 1553), (36, .union 1794 1556), (19, .union 1794 1572), (22, .union 1794 1576), (44, .union 1796 15),
  (29, .union 1796 39), (11, .union 1796 1546), (18, .union 1796 1560), (29, .union 1796 1569), (65, .union 1798 1537),
  (86, .union 1800 1558), (44, .union 1800 1572), (65, .union 1802 1537), (60, .union 1804 1537), (18, .union 1808 1548),
  (8, .union 1808 1570), (104, .union 1808 1576), (36, .union 1810 1544), (3, .union 1810 1545), (26, .union 1810 1548),
  (60, .union 1812 1537), (60, .union 1816 1537), (17, .union 1817 1538), (6, .union 1817 1542), (4, .union 1817 1570),
  (4, .union 1817 1571), (62, .union 1820 1537), (10, .union 1824 15), (38, .union 1824 190), (68, .union 1824 1550),
  (13, .union 1824 1556), (48, .union 1826 1537), (17, .union 1826 1540), (10, .union 1827 1556), (60, .union 1828 1552),
  (46, .union 1832 1537), (14, .union 1832 1570), (18, .union 1833 1540), (2, .union 1836 1537), (60, .union 1840 1537),
  (44, .union 1842 1537), (31, .union 1844 1537), (62, .union 1848 1537), (66, .union 1920 1537), (34, .union 1920 1545),
  (28, .union 1922 1537), (22, .union 1924 1537), (22, .union 1928 1537), (22, .union 1936 1537), (22, .union 1952 1537),
  (28, .union 1984 1554), (79, .union 1984 1570), (4, .union 1984 1572), (107, .union 1985 1542), (28, .union 1985 1548),
  (24, .union 1986 1552), (17, .union 1988 1538), (17, .union 1992 1539), (17, .union 2000 1538), (17, .union 2016 1552),
  (1100, .known 2047), (664, .known 2046), (843, .known 2045), (832, .known 2043), (832, .known 2039),
  (832, .known 2031), (832, .known 2015), (1000, .known 1983), (156, .fixed 131 false), (152, .fixed 133 false),
  (212, .fixed 134 false), (152, .fixed 137 false), (212, .fixed 138 false), (208, .fixed 140 false), (152, .fixed 145 false),
  (212, .fixed 146 false), (208, .fixed 148 false), (208, .fixed 152 false), (152, .fixed 161 false), (212, .fixed 162 false),
  (208, .fixed 164 false), (208, .fixed 168 false), (208, .fixed 176 false), (162, .fixed 259 false), (159, .fixed 261 false),
  (218, .fixed 262 false), (159, .fixed 265 false), (218, .fixed 266 false), (215, .fixed 268 false), (159, .fixed 273 false),
  (218, .fixed 274 false), (215, .fixed 276 false), (215, .fixed 280 false), (159, .fixed 289 false), (218, .fixed 290 false),
  (215, .fixed 292 false), (215, .fixed 296 false), (215, .fixed 304 false), (180, .fixed 7 false), (180, .fixed 11 false),
  (176, .fixed 13 false), (236, .fixed 14 false), (180, .fixed 19 false), (176, .fixed 21 false), (236, .fixed 22 false),
  (176, .fixed 25 false), (236, .fixed 26 false), (232, .fixed 28 false), (180, .fixed 35 false), (176, .fixed 37 false),
  (236, .fixed 38 false), (176, .fixed 41 false), (236, .fixed 42 false), (232, .fixed 44 false), (176, .fixed 49 false),
  (236, .fixed 50 false), (232, .fixed 52 false), (232, .fixed 56 false), (135, .fixed 385 false), (195, .fixed 386 false),
  (191, .fixed 388 false), (191, .fixed 392 false), (191, .fixed 400 false), (191, .fixed 416 false), (18030, .fixed 1537 true)]

def sevenTree6Node13 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix13 :=
  .leaf sevenTree6Combo13 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix13
    sevenTree6Combo13 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node13

end UnionClosedBoundary.FiniteMask
