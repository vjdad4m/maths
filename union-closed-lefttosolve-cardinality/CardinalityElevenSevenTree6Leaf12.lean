import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo12 : ShapeLPCombo 11 := [
  (6, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (26, .score 7), (10, .score 8), (27, .score 9), (27, .union 1560 1539),
  (27, .union 1560 1541), (13, .union 1565 1554), (27, .union 1593 1554), (279, .union 1664 15), (293, .union 1664 23),
  (279, .union 1664 27), (279, .union 1664 29), (279, .union 1664 30), (263, .union 1664 31), (279, .union 1664 39),
  (279, .union 1664 43), (279, .union 1664 45), (293, .union 1664 46), (263, .union 1664 47), (293, .union 1664 51),
  (279, .union 1664 53), (279, .union 1664 54), (263, .union 1664 55), (279, .union 1664 57), (279, .union 1664 58),
  (263, .union 1664 59), (279, .union 1664 60), (263, .union 1664 61), (263, .union 1664 62), (221, .union 1664 63),
  (130, .union 1664 135), (100, .union 1664 139), (130, .union 1664 141), (100, .union 1664 142), (43, .union 1664 143),
  (100, .union 1664 147), (100, .union 1664 149), (100, .union 1664 150), (43, .union 1664 151), (130, .union 1664 153),
  (100, .union 1664 154), (30, .union 1664 155), (100, .union 1664 156), (43, .union 1664 157), (43, .union 1664 158),
  (100, .union 1664 163), (100, .union 1664 165), (100, .union 1664 166), (43, .union 1664 167), (100, .union 1664 169),
  (100, .union 1664 170), (43, .union 1664 171), (100, .union 1664 172), (43, .union 1664 173), (43, .union 1664 174),
  (100, .union 1664 177), (117, .union 1664 178), (43, .union 1664 179), (100, .union 1664 180), (43, .union 1664 181),
  (30, .union 1664 182), (100, .union 1664 184), (43, .union 1664 185), (43, .union 1664 186), (43, .union 1664 188),
  (244, .union 1664 263), (244, .union 1664 267), (244, .union 1664 269), (244, .union 1664 270), (219, .union 1664 271),
  (244, .union 1664 275), (244, .union 1664 277), (244, .union 1664 278), (219, .union 1664 279), (244, .union 1664 281),
  (244, .union 1664 282), (219, .union 1664 283), (244, .union 1664 284), (219, .union 1664 285), (219, .union 1664 286),
  (170, .union 1664 287), (244, .union 1664 291), (244, .union 1664 293), (244, .union 1664 294), (219, .union 1664 295),
  (244, .union 1664 297), (244, .union 1664 298), (219, .union 1664 299), (244, .union 1664 300), (219, .union 1664 301),
  (219, .union 1664 302), (244, .union 1664 305), (244, .union 1664 306), (219, .union 1664 307), (244, .union 1664 308),
  (219, .union 1664 309), (219, .union 1664 310), (170, .union 1664 311), (244, .union 1664 312), (219, .union 1664 313),
  (219, .union 1664 314), (219, .union 1664 316), (64, .union 1664 387), (64, .union 1664 389), (64, .union 1664 390),
  (64, .union 1664 393), (64, .union 1664 394), (64, .union 1664 396), (64, .union 1664 401), (64, .union 1664 402),
  (64, .union 1664 404), (64, .union 1664 408), (64, .union 1664 417), (64, .union 1664 418), (64, .union 1664 420),
  (64, .union 1664 424), (64, .union 1664 432), (147, .union 1664 448), (120, .union 1664 449), (120, .union 1664 450),
  (67, .union 1664 451), (120, .union 1664 452), (67, .union 1664 453), (67, .union 1664 454), (120, .union 1664 456),
  (67, .union 1664 457), (67, .union 1664 458), (67, .union 1664 460), (120, .union 1664 464), (67, .union 1664 465),
  (67, .union 1664 466), (67, .union 1664 468), (67, .union 1664 472), (201, .union 1664 480), (67, .union 1664 481),
  (67, .union 1664 482), (67, .union 1664 484), (67, .union 1664 488), (67, .union 1664 496), (119, .union 1664 1539),
  (119, .union 1664 1541), (146, .union 1664 1542), (100, .union 1664 1543), (146, .union 1664 1545), (146, .union 1664 1546),
  (100, .union 1664 1547), (146, .union 1664 1548), (100, .union 1664 1549), (100, .union 1664 1550), (29, .union 1664 1551),
  (133, .union 1664 1553), (100, .union 1664 1555), (146, .union 1664 1556), (100, .union 1664 1557), (100, .union 1664 1558),
  (29, .union 1664 1559), (100, .union 1664 1561), (100, .union 1664 1562), (56, .union 1664 1563), (100, .union 1664 1564),
  (43, .union 1664 1565), (29, .union 1664 1566), (146, .union 1664 1569), (146, .union 1664 1570), (100, .union 1664 1571),
  (146, .union 1664 1572), (100, .union 1664 1573), (100, .union 1664 1574), (29, .union 1664 1575), (119, .union 1664 1576),
  (100, .union 1664 1577), (100, .union 1664 1578), (100, .union 1664 1580), (29, .union 1664 1582), (119, .union 1664 1584),
  (100, .union 1664 1585), (100, .union 1664 1586), (29, .union 1664 1587), (100, .union 1664 1588), (43, .union 1664 1589),
  (29, .union 1664 1590), (100, .union 1664 1592), (3, .union 1664 1593), (29, .union 1664 1594), (29, .union 1664 1596),
  (13, .union 1670 1554), (13, .union 1670 1560), (27, .union 1673 1584), (27, .union 1674 1560), (27, .union 1676 1560),
  (13, .union 1681 1576), (13, .union 1684 1553), (13, .union 1684 1576), (13, .union 1697 155), (13, .union 1697 182),
  (13, .union 1698 1554), (13, .union 1698 1560), (27, .union 1700 1554), (140, .union 1792 1664), (111, .union 1793 1664),
  (111, .union 1794 1664), (57, .union 1795 1664), (111, .union 1796 1664), (57, .union 1797 1664), (57, .union 1798 1664),
  (111, .union 1800 1664), (57, .union 1801 1664), (57, .union 1802 1664), (57, .union 1804 1664), (111, .union 1808 1664),
  (57, .union 1809 1664), (57, .union 1810 1664), (57, .union 1812 1664), (57, .union 1816 1664), (111, .union 1824 1664),
  (57, .union 1825 1664), (57, .union 1826 1664), (57, .union 1828 1664), (57, .union 1832 1664), (57, .union 1840 1664),
  (42, .union 1920 1554), (29, .union 1920 1581), (10, .union 1984 1554), (12, .union 1984 1560), (29, .union 1984 1579),
  (1100, .known 2047), (871, .known 2046), (871, .known 2045), (871, .known 2043), (871, .known 2039),
  (871, .known 2031), (871, .known 2015), (1000, .known 1983), (132, .fixed 131 false), (132, .fixed 133 false),
  (132, .fixed 134 false), (132, .fixed 137 false), (132, .fixed 138 false), (132, .fixed 140 false), (132, .fixed 145 false),
  (132, .fixed 146 false), (132, .fixed 148 false), (132, .fixed 152 false), (132, .fixed 161 false), (132, .fixed 162 false),
  (132, .fixed 164 false), (132, .fixed 168 false), (132, .fixed 176 false), (244, .fixed 259 false), (244, .fixed 261 false),
  (244, .fixed 262 false), (244, .fixed 265 false), (244, .fixed 266 false), (244, .fixed 268 false), (244, .fixed 273 false),
  (244, .fixed 274 false), (244, .fixed 276 false), (244, .fixed 280 false), (244, .fixed 289 false), (244, .fixed 290 false),
  (244, .fixed 292 false), (244, .fixed 296 false), (244, .fixed 304 false), (271, .fixed 7 false), (271, .fixed 11 false),
  (271, .fixed 13 false), (271, .fixed 14 false), (271, .fixed 19 false), (271, .fixed 21 false), (271, .fixed 22 false),
  (271, .fixed 25 false), (271, .fixed 26 false), (271, .fixed 28 false), (271, .fixed 35 false), (271, .fixed 37 false),
  (271, .fixed 38 false), (271, .fixed 41 false), (271, .fixed 42 false), (271, .fixed 44 false), (271, .fixed 49 false),
  (271, .fixed 50 false), (271, .fixed 52 false), (271, .fixed 56 false), (104, .fixed 385 false), (104, .fixed 386 false),
  (104, .fixed 388 false), (104, .fixed 392 false), (104, .fixed 400 false), (104, .fixed 416 false), (168, .fixed 1537 false),
  (168, .fixed 1538 false), (168, .fixed 1540 false), (168, .fixed 1544 false), (168, .fixed 1552 false), (168, .fixed 1568 false),
  (25992, .fixed 1664 true)]

def sevenTree6Node12 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix12 :=
  .leaf sevenTree6Combo12 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix12
    sevenTree6Combo12 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node12

end UnionClosedBoundary.FiniteMask
