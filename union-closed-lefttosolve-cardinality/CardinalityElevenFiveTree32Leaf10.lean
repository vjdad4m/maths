import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo10 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (18, .score 4), (19, .score 6),
  (10, .score 7), (9, .score 8), (18, .score 9), (25, .union 89 71), (11, .union 90 7),
  (78, .union 90 71), (79, .union 323 197), (1, .union 325 197), (32, .union 325 198), (9, .union 326 197),
  (212, .union 1600 7), (182, .union 1600 27), (182, .union 1600 29), (182, .union 1600 30), (4, .union 1600 91),
  (4, .union 1600 93), (4, .union 1600 94), (181, .union 1600 135), (167, .union 1600 153), (167, .union 1600 154),
  (100, .union 1600 155), (167, .union 1600 156), (100, .union 1600 157), (100, .union 1600 158), (88, .union 1600 195),
  (56, .union 1600 198), (74, .union 1600 216), (193, .union 1600 263), (178, .union 1600 281), (178, .union 1600 282),
  (114, .union 1600 283), (178, .union 1600 284), (114, .union 1600 285), (114, .union 1600 286), (9, .union 1600 337),
  (9, .union 1600 338), (9, .union 1600 340), (85, .union 1600 344), (178, .union 1600 387), (178, .union 1600 389),
  (178, .union 1600 390), (113, .union 1600 391), (87, .union 1600 401), (87, .union 1600 402), (87, .union 1600 404),
  (163, .union 1600 408), (136, .union 1600 448), (83, .union 1600 480), (92, .union 1600 481), (92, .union 1600 482),
  (118, .union 1600 1543), (91, .union 1600 1553), (91, .union 1600 1554), (8, .union 1600 1555), (91, .union 1600 1556),
  (8, .union 1600 1557), (8, .union 1600 1558), (101, .union 1600 1561), (101, .union 1600 1562), (101, .union 1600 1564),
  (40, .union 1601 452), (15, .union 1601 1552), (34, .union 1601 1560), (74, .union 1602 480), (15, .union 1602 1552),
  (4, .union 1603 452), (26, .union 1604 449), (15, .union 1604 1552), (34, .union 1604 1560), (4, .union 1605 450),
  (4, .union 1606 1560), (36, .union 1607 450), (7, .union 1607 452), (4, .union 1607 484), (97, .union 1607 1552),
  (73, .union 1607 1560), (186, .union 1664 1600), (14, .union 1664 1604), (73, .union 1665 484), (35, .union 1665 1541),
  (59, .union 1665 1600), (21, .union 1666 1560), (145, .union 1666 1600), (53, .union 1667 326), (47, .union 1667 1600),
  (8, .union 1668 86), (57, .union 1668 275), (102, .union 1668 278), (135, .union 1669 1600), (21, .union 1670 323),
  (1, .union 1670 1539), (79, .union 1670 1600), (76, .union 1680 1600), (82, .union 1688 1600), (89, .union 1728 92),
  (48, .union 1728 147), (91, .union 1728 149), (4, .union 1728 325), (18, .union 1728 327), (7, .union 1729 325),
  (38, .union 1729 326), (20, .union 1730 275), (3, .union 1730 325), (109, .union 1730 1541), (5, .union 1792 83),
  (63, .union 1792 89), (62, .union 1792 277), (45, .union 1792 449), (34, .union 1792 452), (118, .union 1793 31),
  (8, .union 1793 83), (52, .union 1793 1542), (43, .union 1794 147), (91, .union 1794 150), (40, .union 1794 277),
  (3, .union 1794 480), (114, .union 1795 1600), (106, .union 1796 23), (13, .union 1796 85), (5, .union 1796 86),
  (4, .union 1796 199), (14, .union 1796 449), (16, .union 1796 484), (10, .union 1796 1539), (11, .union 1796 1728),
  (114, .union 1797 1600), (114, .union 1798 1600), (79, .union 1799 1600), (88, .union 1808 1600), (3, .union 1809 1600),
  (3, .union 1810 1600), (3, .union 1812 1600), (42, .union 1816 1539), (55, .union 1816 1600), (26, .union 1856 275),
  (45, .union 1856 450), (5, .union 1856 1539), (5, .union 1856 1541), (5, .union 1856 1542), (124, .union 1920 1539),
  (6, .union 1920 1541), (33, .union 1920 1542), (96, .union 1921 1600), (96, .union 1922 1600), (118, .union 1923 1600),
  (96, .union 1924 1600), (28, .union 1926 1600), (27, .union 1984 1541), (91, .union 1984 1542), (53, .union 2016 325),
  (1100, .known 2047), (823, .known 2046), (823, .known 2045), (823, .known 2043), (1000, .known 2039),
  (1000, .known 2015), (150, .fixed 67 false), (150, .fixed 69 false), (150, .fixed 70 false), (211, .fixed 131 false),
  (211, .fixed 133 false), (211, .fixed 134 false), (220, .fixed 259 false), (220, .fixed 261 false), (220, .fixed 262 false),
  (139, .fixed 193 false), (139, .fixed 194 false), (139, .fixed 196 false), (148, .fixed 321 false), (148, .fixed 322 false),
  (148, .fixed 324 false), (208, .fixed 385 false), (208, .fixed 386 false), (208, .fixed 388 false), (80, .fixed 81 false),
  (80, .fixed 82 false), (80, .fixed 84 false), (141, .fixed 145 false), (141, .fixed 146 false), (141, .fixed 148 false),
  (150, .fixed 273 false), (150, .fixed 274 false), (150, .fixed 276 false), (152, .fixed 19 false), (152, .fixed 21 false),
  (152, .fixed 22 false), (212, .fixed 25 false), (212, .fixed 26 false), (212, .fixed 28 false), (139, .fixed 88 false),
  (200, .fixed 152 false), (209, .fixed 280 false), (212, .fixed 1537 false), (212, .fixed 1538 false), (212, .fixed 1540 false),
  (68, .fixed 208 false), (77, .fixed 336 false), (138, .fixed 400 false), (7022, .fixed 1600 true)]

def fiveTree32Node10 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix10 :=
  .leaf fiveTree32Combo10 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix10
    fiveTree32Combo10 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node10

end UnionClosedBoundary.FiniteMask
