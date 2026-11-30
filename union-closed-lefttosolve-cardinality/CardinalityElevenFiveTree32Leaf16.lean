import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo16 : ShapeLPCombo 11 := [
  (116, .score 0), (55, .score 1), (55, .score 2), (296, .score 4), (150, .score 6),
  (87, .score 7), (108, .score 8), (133, .score 9), (1547, .union 81 26), (800, .union 81 27),
  (1353, .union 81 30), (264, .union 81 31), (1390, .union 81 71), (117, .union 88 71), (493, .union 90 81),
  (111, .union 92 82), (86, .union 146 25), (530, .union 146 28), (1119, .union 158 81), (309, .union 195 152),
  (511, .union 197 145), (162, .union 197 154), (1029, .union 198 156), (553, .union 199 91), (56, .union 208 7),
  (216, .union 208 146), (207, .union 216 7), (92, .union 263 28), (109, .union 263 146), (1015, .union 263 152),
  (182, .union 273 135), (612, .union 274 7), (176, .union 274 273), (316, .union 276 7), (1172, .union 280 135),
  (318, .union 281 135), (870, .union 282 7), (226, .union 284 7), (326, .union 284 25), (243, .union 284 135),
  (75, .union 284 197), (350, .union 286 81), (111, .union 323 135), (37, .union 323 156), (984, .union 323 195),
  (93, .union 325 25), (211, .union 325 148), (514, .union 325 153), (413, .union 326 25), (800, .union 326 29),
  (472, .union 326 276), (120, .union 336 7), (11, .union 344 7), (1163, .union 387 22), (126, .union 387 148),
  (102, .union 387 154), (314, .union 387 325), (199, .union 389 25), (925, .union 389 28), (581, .union 389 197),
  (603, .union 390 148), (803, .union 390 154), (852, .union 390 198), (733, .union 391 19), (91, .union 402 81),
  (91, .union 404 81), (1304, .union 451 81), (901, .union 453 81), (1848, .union 454 81), (1086, .union 486 81),
  (307, .union 1537 23), (68, .union 1537 82), (68, .union 1537 84), (382, .union 1537 92), (21, .union 1537 147),
  (21, .union 1537 149), (573, .union 1537 150), (377, .union 1537 278), (8, .union 1537 448), (428, .union 1537 480),
  (2684, .union 1538 81), (257, .union 1539 91), (2684, .union 1540 81), (287, .union 1543 483), (77, .union 1558 81),
  (680, .union 1562 1541), (680, .union 1564 1539), (776, .union 1600 263), (584, .union 1600 408), (402, .union 1600 480),
  (155, .union 1600 1543), (94, .union 1600 1553), (4, .union 1600 1561), (333, .union 1601 482), (1069, .union 1601 1560),
  (35, .union 1602 195), (637, .union 1602 391), (636, .union 1602 1541), (647, .union 1602 1556), (372, .union 1603 482),
  (628, .union 1603 1541), (846, .union 1604 449), (135, .union 1604 481), (973, .union 1604 1552), (1000, .union 1605 1543),
  (162, .union 1606 135), (1192, .union 1606 1539), (297, .union 1606 1543), (25, .union 1606 1552), (3998, .union 1607 81),
  (287, .union 1607 485), (50, .union 1664 481), (2411, .union 1664 1542), (377, .union 1665 450), (1599, .union 1665 484),
  (565, .union 1666 400), (822, .union 1666 452), (737, .union 1666 481), (404, .union 1666 1542), (1300, .union 1667 448),
  (401, .union 1667 480), (108, .union 1668 71), (1843, .union 1668 81), (315, .union 1668 82), (262, .union 1668 84),
  (1383, .union 1669 81), (139, .union 1669 199), (179, .union 1669 327), (5191, .union 1670 81), (1022, .union 1671 450),
  (185, .union 1671 482), (361, .union 1680 81), (330, .union 1688 81), (1669, .union 1728 81), (650, .union 1729 81),
  (1326, .union 1730 81), (1326, .union 1732 81), (763, .union 1734 91), (733, .union 1792 21), (1575, .union 1792 81),
  (1779, .union 1793 81), (2332, .union 1794 81), (1461, .union 1795 81), (2332, .union 1796 81), (1461, .union 1797 81),
  (2136, .union 1798 81), (275, .union 1799 448), (577, .union 1799 452), (71, .union 1799 1560), (165, .union 1808 84),
  (90, .union 1816 81), (94, .union 1856 81), (762, .union 1856 88), (218, .union 1856 199), (399, .union 1856 327),
  (92, .union 1857 327), (318, .union 1857 1541), (1086, .union 1858 81), (1086, .union 1860 81), (480, .union 1862 91),
  (2046, .union 1920 81), (1111, .union 1921 81), (1787, .union 1922 81), (199, .union 1923 482), (311, .union 1923 1543),
  (1787, .union 1924 81), (510, .union 1925 482), (661, .union 1926 480), (647, .union 1926 1554), (736, .union 1984 81),
  (67, .union 1986 1539), (67, .union 1988 1539), (1181, .union 2016 81), (11000, .known 2047), (7559, .known 2046),
  (8849, .known 2045), (8849, .known 2043), (10000, .known 2039), (10000, .known 2015), (1751, .fixed 67 false),
  (1751, .fixed 69 false), (2181, .fixed 70 false), (2197, .fixed 131 false), (2197, .fixed 133 false), (2626, .fixed 134 false),
  (2044, .fixed 259 false), (2044, .fixed 261 false), (2474, .fixed 262 false), (1528, .fixed 193 false), (1958, .fixed 194 false),
  (1958, .fixed 196 false), (1375, .fixed 321 false), (1805, .fixed 322 false), (1805, .fixed 324 false), (1821, .fixed 385 false),
  (2251, .fixed 386 false), (2251, .fixed 388 false), (60174, .fixed 81 true)]

def fiveTree32Node16 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix16 :=
  .leaf fiveTree32Combo16 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix16
    fiveTree32Combo16 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node16

end UnionClosedBoundary.FiniteMask
