import CardinalityElevenFiveTree34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree34Combo3 : ShapeLPCombo 11 := [
  (68, .score 0), (68, .score 1), (68, .score 2), (159, .score 4), (159, .score 5),
  (159, .score 7), (159, .score 8), (159, .score 9), (48, .union 151 59), (245, .union 167 59),
  (591, .union 176 7), (192, .union 184 39), (512, .union 263 184), (615, .union 294 59), (294, .union 294 61),
  (659, .union 304 7), (74, .union 306 60), (500, .union 312 263), (17, .union 391 306), (659, .union 400 7),
  (91, .union 401 59), (91, .union 404 291), (659, .union 416 7), (62, .union 453 177), (595, .union 454 275),
  (23, .union 1537 53), (91, .union 1537 56), (1205, .union 1537 58), (91, .union 1537 305), (909, .union 1537 389),
  (91, .union 1537 448), (664, .union 1538 51), (91, .union 1538 56), (602, .union 1538 390), (91, .union 1538 448),
  (962, .union 1538 449), (58, .union 1539 53), (909, .union 1539 54), (706, .union 1539 61), (668, .union 1539 165),
  (91, .union 1540 56), (205, .union 1540 63), (250, .union 1540 279), (91, .union 1540 308), (308, .union 1540 390),
  (556, .union 1540 449), (205, .union 1540 455), (705, .union 1540 464), (1205, .union 1541 56), (886, .union 1541 163),
  (159, .union 1541 291), (91, .union 1541 420), (1205, .union 1542 60), (314, .union 1542 275), (5, .union 1542 449),
  (818, .union 1542 451), (1223, .union 1543 57), (182, .union 1543 451), (1273, .union 1552 448), (1118, .union 1553 452),
  (405, .union 1553 454), (1085, .union 1554 39), (233, .union 1554 391), (576, .union 1556 263), (205, .union 1556 293),
  (742, .union 1556 450), (29, .union 1559 177), (909, .union 1568 166), (318, .union 1568 448), (214, .union 1569 62),
  (68, .union 1569 176), (314, .union 1569 452), (705, .union 1569 480), (909, .union 1570 277), (538, .union 1570 450),
  (244, .union 1571 60), (91, .union 1571 418), (176, .union 1571 453), (314, .union 1571 1555), (176, .union 1571 1559),
  (202, .union 1572 151), (139, .union 1572 263), (91, .union 1572 402), (91, .union 1572 417), (205, .union 1575 312),
  (91, .union 1592 178), (659, .union 1592 291), (705, .union 1664 278), (91, .union 1664 452), (977, .union 1664 1573),
  (874, .union 1665 23), (648, .union 1665 453), (374, .union 1666 53), (148, .union 1666 62), (1000, .union 1666 1557),
  (686, .union 1667 1555), (450, .union 1668 39), (318, .union 1668 58), (300, .union 1668 62), (205, .union 1668 278),
  (250, .union 1668 295), (909, .union 1669 387), (500, .union 1670 1552), (141, .union 1670 1558), (223, .union 1670 1569),
  (68, .union 1670 1574), (205, .union 1671 1554), (455, .union 1680 53), (250, .union 1680 55), (705, .union 1696 293),
  (914, .union 1792 135), (859, .union 1792 1558), (909, .union 1793 147), (23, .union 1793 163), (91, .union 1793 180),
  (242, .union 1793 450), (258, .union 1793 1574), (245, .union 1794 51), (295, .union 1794 56), (909, .union 1794 149),
  (5, .union 1794 167), (68, .union 1794 1670), (1000, .union 1795 1572), (300, .union 1796 57), (909, .union 1796 150),
  (314, .union 1796 1667), (545, .union 1797 1568), (76, .union 1797 1570), (379, .union 1797 1584), (674, .union 1798 1574),
  (326, .union 1798 1584), (114, .union 1799 453), (91, .union 1799 1669), (705, .union 1808 135), (109, .union 1824 135),
  (595, .union 1824 1543), (103, .union 1920 23), (338, .union 1920 62), (241, .union 1920 165), (23, .union 1920 1573),
  (750, .union 1984 23), (11000, .known 2047), (8568, .known 2046), (8568, .known 2045), (8568, .known 2043),
  (10000, .known 2039), (10000, .known 1983), (1932, .fixed 19 false), (1932, .fixed 21 false), (1932, .fixed 22 false),
  (1932, .fixed 35 false), (1932, .fixed 37 false), (1932, .fixed 38 false), (1932, .fixed 131 false), (1932, .fixed 133 false),
  (1932, .fixed 134 false), (1932, .fixed 259 false), (1932, .fixed 261 false), (1932, .fixed 262 false), (1295, .fixed 145 false),
  (1295, .fixed 146 false), (1295, .fixed 148 false), (1295, .fixed 161 false), (1295, .fixed 162 false), (1295, .fixed 164 false),
  (1295, .fixed 273 false), (1295, .fixed 274 false), (1295, .fixed 276 false), (1295, .fixed 289 false), (1295, .fixed 290 false),
  (1295, .fixed 292 false), (1295, .fixed 49 false), (1295, .fixed 50 false), (1295, .fixed 52 false), (1295, .fixed 385 false),
  (1295, .fixed 386 false), (1295, .fixed 388 false)]

def fiveTree34Node3 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix3 :=
  .leaf fiveTree34Combo3 (lpPass_from_binaryGeneric fiveTree34Shape (shapeKnown 11 fiveTree34Shape) fiveTree34Fix3
    fiveTree34Combo3 fiveTree34Slots fiveTree34Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree34Node3

end UnionClosedBoundary.FiniteMask
