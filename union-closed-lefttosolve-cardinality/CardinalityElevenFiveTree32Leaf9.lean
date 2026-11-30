import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo9 : ShapeLPCombo 11 := [
  (84, .score 0), (84, .score 1), (84, .score 2), (225, .score 4), (124, .score 6),
  (124, .score 7), (124, .score 8), (153, .score 9), (761, .union 71 31), (357, .union 83 7),
  (226, .union 85 23), (37, .union 89 30), (12, .union 155 7), (325, .union 158 71), (1075, .union 195 30),
  (356, .union 197 30), (731, .union 216 135), (24, .union 216 197), (840, .union 263 198), (538, .union 282 156),
  (325, .union 283 7), (473, .union 284 7), (639, .union 284 154), (283, .union 325 27), (251, .union 325 135),
  (574, .union 325 282), (882, .union 326 281), (755, .union 344 197), (230, .union 387 281), (1266, .union 389 29),
  (853, .union 390 153), (77, .union 451 150), (325, .union 1539 93), (325, .union 1539 94), (325, .union 1539 157),
  (325, .union 1541 286), (77, .union 1541 454), (325, .union 1542 91), (87, .union 1543 285), (313, .union 1552 155),
  (73, .union 1562 449), (91, .union 1562 1539), (668, .union 1562 1541), (91, .union 1562 1542), (497, .union 1564 135),
  (426, .union 1564 198), (1114, .union 1601 480), (641, .union 1601 484), (1036, .union 1602 387), (365, .union 1602 449),
  (224, .union 1602 1552), (131, .union 1602 1561), (513, .union 1603 391), (598, .union 1603 1552), (307, .union 1604 408),
  (1000, .union 1604 481), (909, .union 1605 450), (259, .union 1606 153), (852, .union 1606 448), (131, .union 1607 390),
  (490, .union 1616 1543), (487, .union 1624 1542), (203, .union 1665 29), (473, .union 1665 154), (574, .union 1665 156),
  (191, .union 1665 195), (237, .union 1665 285), (77, .union 1665 453), (783, .union 1666 263), (972, .union 1666 323),
  (449, .union 1667 408), (441, .union 1667 480), (221, .union 1667 1552), (777, .union 1668 92), (357, .union 1668 147),
  (513, .union 1668 327), (109, .union 1668 480), (896, .union 1669 1560), (754, .union 1670 90), (357, .union 1670 149),
  (131, .union 1671 1553), (436, .union 1680 1556), (54, .union 1680 1669), (487, .union 1688 1553), (280, .union 1728 150),
  (513, .union 1728 199), (222, .union 1728 1541), (384, .union 1728 1542), (357, .union 1729 277), (157, .union 1729 325),
  (162, .union 1729 1669), (193, .union 1730 1539), (482, .union 1730 1541), (616, .union 1732 89), (59, .union 1732 1539),
  (357, .union 1793 278), (293, .union 1793 323), (721, .union 1793 452), (384, .union 1793 1604), (384, .union 1794 326),
  (188, .union 1794 452), (1000, .union 1794 482), (184, .union 1794 484), (526, .union 1795 27), (175, .union 1795 484),
  (410, .union 1795 1556), (357, .union 1796 275), (606, .union 1796 1560), (793, .union 1796 1561), (130, .union 1797 197),
  (846, .union 1797 1554), (458, .union 1798 89), (553, .union 1798 448), (99, .union 1798 1560), (131, .union 1799 1553),
  (169, .union 1808 90), (320, .union 1808 1539), (487, .union 1816 23), (660, .union 1856 27), (739, .union 1856 1543),
  (143, .union 1857 135), (91, .union 1857 1539), (441, .union 1857 1542), (394, .union 1858 71), (281, .union 1858 390),
  (471, .union 1860 449), (204, .union 1860 1543), (880, .union 1920 7), (384, .union 1920 1539), (135, .union 1920 1797),
  (131, .union 1921 85), (357, .union 1921 86), (188, .union 1921 90), (89, .union 1922 1541), (384, .union 1922 1542),
  (202, .union 1922 1605), (335, .union 1924 92), (249, .union 1924 1541), (27, .union 1924 1543), (65, .union 1924 1604),
  (143, .union 1984 71), (96, .union 1984 1553), (192, .union 2016 7), (11000, .known 2047), (8238, .known 2046),
  (8238, .known 2045), (8238, .known 2043), (10000, .known 2039), (10000, .known 2015), (1960, .fixed 67 false),
  (1960, .fixed 69 false), (1960, .fixed 70 false), (1960, .fixed 131 false), (1960, .fixed 133 false), (1960, .fixed 134 false),
  (1960, .fixed 259 false), (1960, .fixed 261 false), (1960, .fixed 262 false), (1683, .fixed 193 false), (1683, .fixed 194 false),
  (1683, .fixed 196 false), (1683, .fixed 321 false), (1683, .fixed 322 false), (1683, .fixed 324 false), (1683, .fixed 385 false),
  (1683, .fixed 386 false), (1683, .fixed 388 false), (976, .fixed 81 false), (976, .fixed 82 false), (976, .fixed 84 false),
  (976, .fixed 145 false), (976, .fixed 146 false), (976, .fixed 148 false), (976, .fixed 273 false), (976, .fixed 274 false),
  (976, .fixed 276 false), (1253, .fixed 19 false), (1253, .fixed 21 false), (1253, .fixed 22 false), (1841, .fixed 25 false),
  (1841, .fixed 26 false), (1841, .fixed 28 false), (1563, .fixed 88 false), (1563, .fixed 152 false), (1563, .fixed 280 false),
  (2341, .fixed 1537 false), (2341, .fixed 1538 false), (2341, .fixed 1540 false), (699, .fixed 208 false), (699, .fixed 336 false),
  (699, .fixed 400 false), (2064, .fixed 1600 false), (2064, .fixed 1664 false), (2064, .fixed 1792 false)]

def fiveTree32Node9 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix9 :=
  .leaf fiveTree32Combo9 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix9
    fiveTree32Combo9 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node9

end UnionClosedBoundary.FiniteMask
