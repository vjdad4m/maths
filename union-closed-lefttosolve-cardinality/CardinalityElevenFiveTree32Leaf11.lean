import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo11 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (27, .score 4), (16, .score 6),
  (11, .score 7), (10, .score 8), (9, .score 9), (13, .union 71 23), (5, .union 71 31),
  (30, .union 89 71), (30, .union 90 71), (30, .union 92 71), (209, .union 208 7), (95, .union 208 27),
  (95, .union 208 29), (95, .union 208 30), (143, .union 208 135), (82, .union 208 153), (82, .union 208 154),
  (82, .union 208 156), (95, .union 208 195), (95, .union 208 197), (95, .union 208 198), (17, .union 216 135),
  (163, .union 263 208), (85, .union 281 208), (85, .union 282 208), (85, .union 284 208), (98, .union 323 208),
  (98, .union 325 208), (98, .union 326 208), (26, .union 336 208), (20, .union 344 208), (150, .union 387 208),
  (150, .union 389 208), (150, .union 390 208), (8, .union 1555 208), (8, .union 1557 448), (8, .union 1558 208),
  (73, .union 1562 448), (34, .union 1562 1541), (108, .union 1564 208), (88, .union 1600 208), (71, .union 1600 480),
  (65, .union 1600 1556), (70, .union 1601 450), (85, .union 1601 452), (38, .union 1601 1542), (73, .union 1602 208),
  (25, .union 1602 480), (57, .union 1602 484), (37, .union 1602 1552), (124, .union 1603 208), (123, .union 1604 208),
  (7, .union 1604 1552), (62, .union 1604 1554), (124, .union 1605 208), (124, .union 1606 208), (57, .union 1607 208),
  (32, .union 1616 1539), (28, .union 1624 208), (44, .union 1664 448), (29, .union 1664 480), (76, .union 1664 1541),
  (92, .union 1664 1542), (23, .union 1664 1560), (137, .union 1665 208), (53, .union 1665 391), (24, .union 1665 482),
  (11, .union 1665 484), (19, .union 1665 1560), (158, .union 1666 208), (67, .union 1666 408), (19, .union 1666 1560),
  (187, .union 1667 208), (15, .union 1668 448), (67, .union 1668 481), (153, .union 1668 1539), (8, .union 1668 1552),
  (263, .union 1669 208), (279, .union 1670 208), (247, .union 1671 208), (41, .union 1680 480), (43, .union 1680 1542),
  (84, .union 1688 208), (30, .union 1688 400), (3, .union 1728 277), (3, .union 1728 278), (8, .union 1728 327),
  (15, .union 1728 450), (25, .union 1728 481), (17, .union 1728 1543), (108, .union 1728 1561), (94, .union 1729 208),
  (14, .union 1729 1560), (108, .union 1730 1541), (108, .union 1732 208), (37, .union 1792 400), (4, .union 1792 408),
  (15, .union 1792 449), (25, .union 1792 484), (186, .union 1792 1543), (247, .union 1793 208), (247, .union 1794 208),
  (190, .union 1795 208), (247, .union 1796 208), (190, .union 1797 208), (190, .union 1798 208), (283, .union 1799 208),
  (19, .union 1808 391), (68, .union 1808 482), (95, .union 1816 208), (5, .union 1856 199), (109, .union 1856 208),
  (68, .union 1856 1552), (111, .union 1857 208), (6, .union 1858 208), (39, .union 1858 1541), (31, .union 1858 1552),
  (35, .union 1858 1554), (4, .union 1859 283), (6, .union 1860 208), (3, .union 1860 275), (70, .union 1860 449),
  (32, .union 1860 1556), (4, .union 1861 208), (4, .union 1862 91), (136, .union 1920 208), (97, .union 1920 1553),
  (70, .union 1921 208), (105, .union 1921 1560), (174, .union 1922 208), (79, .union 1923 208), (174, .union 1924 208),
  (79, .union 1925 208), (79, .union 1926 208), (16, .union 1936 1539), (55, .union 1984 1539), (84, .union 1984 1542),
  (204, .union 2016 208), (1100, .known 2047), (809, .known 2046), (809, .known 2045), (809, .known 2043),
  (1000, .known 2039), (1000, .known 2015), (159, .fixed 67 false), (159, .fixed 69 false), (159, .fixed 70 false),
  (199, .fixed 131 false), (199, .fixed 133 false), (199, .fixed 134 false), (201, .fixed 259 false), (201, .fixed 261 false),
  (201, .fixed 262 false), (149, .fixed 193 false), (149, .fixed 194 false), (149, .fixed 196 false), (151, .fixed 321 false),
  (151, .fixed 322 false), (151, .fixed 324 false), (191, .fixed 385 false), (191, .fixed 386 false), (191, .fixed 388 false),
  (34, .fixed 81 false), (34, .fixed 82 false), (34, .fixed 84 false), (75, .fixed 145 false), (75, .fixed 146 false),
  (75, .fixed 148 false), (77, .fixed 273 false), (77, .fixed 274 false), (77, .fixed 276 false), (85, .fixed 19 false),
  (85, .fixed 21 false), (85, .fixed 22 false), (149, .fixed 25 false), (149, .fixed 26 false), (149, .fixed 28 false),
  (98, .fixed 88 false), (138, .fixed 152 false), (141, .fixed 280 false), (275, .fixed 1537 false), (275, .fixed 1538 false),
  (275, .fixed 1540 false), (7689, .fixed 208 true)]

def fiveTree32Node11 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix11 :=
  .leaf fiveTree32Combo11 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix11
    fiveTree32Combo11 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node11

end UnionClosedBoundary.FiniteMask
