import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo12 : ShapeLPCombo 11 := [
  (4, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (4, .score 4),
  (34, .score 6), (8, .score 7), (5, .score 8), (35, .score 9), (11, .union 1539 269),
  (15, .union 1539 345), (51, .union 1539 396), (58, .union 1542 89), (17, .union 1542 205), (58, .union 1545 212),
  (21, .union 1545 402), (17, .union 1546 218), (8, .union 1546 333), (85, .union 1546 337), (85, .union 1548 325),
  (12, .union 1548 330), (22, .union 1548 449), (80, .union 1553 329), (7, .union 1553 346), (4, .union 1554 329),
  (57, .union 1554 330), (112, .union 1556 393), (8, .union 1556 1551), (35, .union 1560 89), (58, .union 1560 201),
  (15, .union 1560 330), (354, .union 1600 15), (346, .union 1600 23), (362, .union 1600 27), (362, .union 1600 29),
  (346, .union 1600 30), (388, .union 1600 31), (93, .union 1600 71), (246, .union 1600 75), (93, .union 1600 77),
  (93, .union 1600 78), (60, .union 1600 79), (93, .union 1600 83), (93, .union 1600 85), (93, .union 1600 86),
  (60, .union 1600 87), (93, .union 1600 90), (60, .union 1600 91), (93, .union 1600 92), (60, .union 1600 93),
  (60, .union 1600 94), (327, .union 1600 135), (327, .union 1600 139), (327, .union 1600 141), (327, .union 1600 142),
  (346, .union 1600 143), (327, .union 1600 147), (327, .union 1600 149), (327, .union 1600 150), (346, .union 1600 151),
  (327, .union 1600 153), (327, .union 1600 154), (346, .union 1600 155), (327, .union 1600 156), (346, .union 1600 157),
  (346, .union 1600 158), (350, .union 1600 159), (58, .union 1600 195), (58, .union 1600 197), (58, .union 1600 198),
  (17, .union 1600 199), (58, .union 1600 202), (17, .union 1600 203), (58, .union 1600 204), (17, .union 1600 206),
  (58, .union 1600 209), (58, .union 1600 210), (17, .union 1600 211), (17, .union 1600 213), (17, .union 1600 214),
  (58, .union 1600 216), (17, .union 1600 217), (17, .union 1600 220), (354, .union 1600 263), (354, .union 1600 267),
  (342, .union 1600 269), (354, .union 1600 270), (379, .union 1600 271), (354, .union 1600 275), (354, .union 1600 277),
  (354, .union 1600 278), (379, .union 1600 279), (354, .union 1600 281), (354, .union 1600 282), (379, .union 1600 283),
  (354, .union 1600 284), (379, .union 1600 285), (379, .union 1600 286), (389, .union 1600 287), (85, .union 1600 323),
  (85, .union 1600 326), (50, .union 1600 327), (50, .union 1600 331), (85, .union 1600 332), (42, .union 1600 333),
  (50, .union 1600 334), (85, .union 1600 338), (50, .union 1600 339), (85, .union 1600 340), (50, .union 1600 341),
  (50, .union 1600 342), (85, .union 1600 344), (35, .union 1600 345), (43, .union 1600 346), (50, .union 1600 348),
  (319, .union 1600 387), (319, .union 1600 389), (319, .union 1600 390), (336, .union 1600 391), (207, .union 1600 393),
  (319, .union 1600 394), (336, .union 1600 395), (268, .union 1600 396), (336, .union 1600 397), (336, .union 1600 398),
  (319, .union 1600 401), (298, .union 1600 402), (336, .union 1600 403), (319, .union 1600 404), (336, .union 1600 405),
  (336, .union 1600 406), (339, .union 1600 407), (319, .union 1600 408), (336, .union 1600 409), (336, .union 1600 410),
  (339, .union 1600 411), (336, .union 1600 412), (339, .union 1600 413), (339, .union 1600 414), (77, .union 1600 448),
  (28, .union 1600 449), (50, .union 1600 450), (8, .union 1600 451), (50, .union 1600 452), (8, .union 1600 453),
  (50, .union 1600 456), (8, .union 1600 457), (8, .union 1600 458), (50, .union 1600 464), (8, .union 1600 465),
  (85, .union 1600 480), (50, .union 1600 481), (50, .union 1600 482), (50, .union 1600 484), (50, .union 1600 488),
  (50, .union 1600 496), (92, .union 1600 1543), (92, .union 1600 1547), (92, .union 1600 1549), (92, .union 1600 1550),
  (42, .union 1600 1551), (92, .union 1600 1555), (92, .union 1600 1557), (92, .union 1600 1558), (50, .union 1600 1559),
  (92, .union 1600 1561), (92, .union 1600 1562), (35, .union 1600 1563), (92, .union 1600 1564), (35, .union 1600 1565),
  (50, .union 1600 1566), (8, .union 1664 15), (15, .union 1664 23), (15, .union 1664 30), (15, .union 1664 1563),
  (15, .union 1664 1565), (85, .union 1665 1600), (85, .union 1666 1600), (50, .union 1667 1600), (85, .union 1668 1600),
  (50, .union 1669 1600), (50, .union 1670 1600), (85, .union 1672 1600), (50, .union 1673 1600), (50, .union 1674 1600),
  (50, .union 1676 1600), (85, .union 1680 1600), (50, .union 1681 1600), (50, .union 1682 1600), (50, .union 1684 1600),
  (50, .union 1688 1600), (81, .union 1792 1541), (44, .union 1792 1542), (111, .union 1793 1600), (111, .union 1794 1600),
  (83, .union 1795 1600), (111, .union 1796 1600), (10, .union 1797 1546), (154, .union 1797 1600), (126, .union 1798 1600),
  (39, .union 1799 1600), (111, .union 1800 1600), (83, .union 1801 1600), (83, .union 1802 1600), (39, .union 1803 1600),
  (83, .union 1804 1600), (21, .union 1805 1553), (18, .union 1805 1554), (39, .union 1806 1600), (111, .union 1808 1600),
  (83, .union 1809 1600), (83, .union 1810 1600), (39, .union 1811 1600), (83, .union 1812 1600), (21, .union 1813 1539),
  (18, .union 1813 1664), (39, .union 1814 1600), (265, .union 1816 1600), (21, .union 1817 1539), (18, .union 1817 1664),
  (39, .union 1818 1541), (39, .union 1820 1600), (11, .union 1920 1553), (11, .union 1920 1560), (54, .union 1920 1600),
  (40, .union 1921 1600), (40, .union 1922 1600), (40, .union 1924 1545), (40, .union 1928 1554), (40, .union 1936 1600),
  (1100, .known 2047), (919, .known 2046), (919, .known 2045), (919, .known 2043), (919, .known 2039),
  (919, .known 2031), (1000, .known 2015), (110, .fixed 67 false), (110, .fixed 69 false), (110, .fixed 70 false),
  (110, .fixed 73 false), (110, .fixed 74 false), (110, .fixed 76 false), (110, .fixed 81 false), (110, .fixed 82 false),
  (110, .fixed 84 false), (110, .fixed 88 false), (292, .fixed 131 false), (292, .fixed 133 false), (292, .fixed 134 false),
  (292, .fixed 137 false), (292, .fixed 138 false), (292, .fixed 140 false), (292, .fixed 145 false), (292, .fixed 146 false),
  (292, .fixed 148 false), (292, .fixed 152 false), (313, .fixed 259 false), (313, .fixed 261 false), (313, .fixed 262 false),
  (313, .fixed 265 false), (313, .fixed 266 false), (313, .fixed 268 false), (313, .fixed 273 false), (313, .fixed 274 false),
  (313, .fixed 276 false), (313, .fixed 280 false), (83, .fixed 193 false), (83, .fixed 194 false), (83, .fixed 196 false),
  (83, .fixed 200 false), (83, .fixed 208 false), (104, .fixed 321 false), (104, .fixed 322 false), (104, .fixed 324 false),
  (104, .fixed 328 false), (104, .fixed 336 false), (286, .fixed 385 false), (286, .fixed 386 false), (286, .fixed 388 false),
  (286, .fixed 392 false), (286, .fixed 400 false), (319, .fixed 7 false), (319, .fixed 11 false), (319, .fixed 13 false),
  (319, .fixed 14 false), (319, .fixed 19 false), (319, .fixed 21 false), (319, .fixed 22 false), (319, .fixed 25 false),
  (319, .fixed 26 false), (319, .fixed 28 false), (131, .fixed 1537 false), (131, .fixed 1538 false), (131, .fixed 1540 false),
  (131, .fixed 1544 false), (131, .fixed 1552 false), (28806, .fixed 1600 true)]

def sixTree12Node12 : ShapeUnsat 11 sixTree12Shape sixTree12Fix12 :=
  .leaf sixTree12Combo12 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix12
    sixTree12Combo12 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node12

end UnionClosedBoundary.FiniteMask
