import CardinalityElevenFiveTree32Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree32Combo18 : ShapeLPCombo 11 := [
  (151, .score 0), (151, .score 1), (75, .score 2), (143, .score 4), (226, .score 6),
  (85, .score 7), (85, .score 8), (85, .score 9), (884, .union 67 19), (1414, .union 67 21),
  (1384, .union 67 25), (2328, .union 67 28), (376, .union 67 30), (360, .union 70 22), (157, .union 82 67),
  (797, .union 84 67), (653, .union 131 22), (863, .union 133 26), (962, .union 133 88), (1826, .union 134 67),
  (437, .union 145 67), (1349, .union 146 67), (1849, .union 148 67), (802, .union 149 67), (914, .union 150 67),
  (2405, .union 152 67), (420, .union 154 67), (2273, .union 156 67), (1007, .union 157 67), (1007, .union 158 67),
  (444, .union 193 145), (653, .union 194 26), (528, .union 208 67), (237, .union 212 67), (179, .union 220 67),
  (439, .union 259 30), (30, .union 259 148), (532, .union 259 154), (295, .union 259 208), (1564, .union 261 67),
  (164, .union 261 196), (665, .union 262 196), (169, .union 262 198), (424, .union 263 26), (1349, .union 273 67),
  (288, .union 274 7), (965, .union 274 67), (1879, .union 276 67), (914, .union 277 67), (914, .union 278 67),
  (2405, .union 280 67), (48, .union 281 194), (420, .union 282 67), (2273, .union 284 67), (1007, .union 285 67),
  (1007, .union 286 67), (482, .union 322 153), (77, .union 336 261), (95, .union 340 67), (179, .union 348 67),
  (904, .union 385 67), (670, .union 385 324), (452, .union 386 27), (1212, .union 386 29), (763, .union 387 67),
  (2290, .union 388 67), (317, .union 390 23), (748, .union 390 67), (7, .union 390 261), (1814, .union 400 67),
  (831, .union 401 67), (831, .union 402 67), (1512, .union 404 67), (2189, .union 408 67), (904, .union 409 67),
  (904, .union 410 67), (1737, .union 412 67), (154, .union 464 67), (77, .union 472 67), (1444, .union 480 67),
  (826, .union 484 67), (77, .union 496 67), (353, .union 1537 67), (914, .union 1537 344), (583, .union 1537 448),
  (957, .union 1538 67), (468, .union 1538 145), (142, .union 1539 92), (112, .union 1539 149), (640, .union 1539 154),
  (223, .union 1539 216), (347, .union 1539 282), (59, .union 1539 283), (358, .union 1540 81), (200, .union 1540 82),
  (317, .union 1540 90), (73, .union 1540 147), (77, .union 1540 153), (233, .union 1540 275), (746, .union 1540 336),
  (142, .union 1540 340), (651, .union 1540 448), (86, .union 1540 450), (99, .union 1541 131), (608, .union 1541 282),
  (634, .union 1541 452), (1017, .union 1542 67), (279, .union 1542 153), (174, .union 1542 155), (133, .union 1542 452),
  (923, .union 1543 67), (2405, .union 1552 67), (92, .union 1553 262), (420, .union 1554 67), (863, .union 1554 1541),
  (2273, .union 1556 67), (1007, .union 1557 67), (1007, .union 1558 67), (1073, .union 1560 7), (325, .union 1560 193),
  (553, .union 1560 389), (1580, .union 1561 67), (181, .union 1561 69), (1757, .union 1562 67), (115, .union 1563 283),
  (2666, .union 1564 67), (1099, .union 1565 67), (1099, .union 1566 67), (557, .union 1600 25), (7, .union 1600 322),
  (73, .union 1600 1561), (155, .union 1601 29), (7, .union 1601 321), (471, .union 1602 196), (573, .union 1603 389),
  (703, .union 1604 281), (186, .union 1604 385), (318, .union 1604 389), (10, .union 1605 29), (86, .union 1605 449),
  (96, .union 1606 386), (369, .union 1616 263), (545, .union 1616 1538), (179, .union 1620 67), (121, .union 1628 67),
  (437, .union 1664 27), (2060, .union 1664 67), (96, .union 1664 274), (216, .union 1664 282), (7, .union 1664 1602),
  (692, .union 1665 216), (7, .union 1665 1600), (1007, .union 1665 1624), (53, .union 1666 263), (840, .union 1666 281),
  (169, .union 1666 326), (516, .union 1666 1553), (542, .union 1666 1560), (221, .union 1667 29), (54, .union 1667 324),
  (135, .union 1667 1560), (451, .union 1668 88), (763, .union 1668 321), (281, .union 1668 322), (321, .union 1668 1560),
  (77, .union 1668 1562), (685, .union 1668 1601), (224, .union 1668 1602), (1653, .union 1669 67), (1653, .union 1670 67),
  (2189, .union 1680 67), (904, .union 1681 67), (904, .union 1682 67), (1737, .union 1684 67), (2564, .union 1688 67),
  (978, .union 1689 67), (1520, .union 1690 67), (2283, .union 1692 67), (391, .union 1728 69), (317, .union 1728 89),
  (705, .union 1728 262), (31, .union 1728 1554), (276, .union 1732 67), (169, .union 1732 325), (381, .union 1732 1538),
  (1886, .union 1792 67), (474, .union 1792 70), (219, .union 1792 131), (68, .union 1792 194), (169, .union 1792 197),
  (104, .union 1793 27), (77, .union 1793 29), (860, .union 1793 30), (160, .union 1793 147), (261, .union 1793 199),
  (84, .union 1793 262), (575, .union 1793 324), (276, .union 1794 31), (846, .union 1794 135), (14, .union 1794 261),
  (984, .union 1794 1553), (400, .union 1795 22), (174, .union 1795 67), (209, .union 1795 153), (37, .union 1795 390),
  (2802, .union 1796 67), (856, .union 1797 92), (544, .union 1797 153), (253, .union 1797 1554), (781, .union 1798 67),
  (411, .union 1798 1667), (2189, .union 1808 67), (904, .union 1809 67), (904, .union 1810 67), (1737, .union 1812 67),
  (2564, .union 1816 67), (978, .union 1817 67), (978, .union 1818 67), (1962, .union 1820 67), (90, .union 1856 84),
  (336, .union 1856 390), (602, .union 1856 1542), (416, .union 1856 1665), (324, .union 1860 131), (502, .union 1860 1537),
  (2574, .union 1920 67), (145, .union 1920 1602), (142, .union 1921 28), (926, .union 1921 67), (111, .union 1921 262),
  (174, .union 1921 1555), (198, .union 1921 1600), (222, .union 1922 67), (24, .union 1922 1554), (985, .union 1922 1600),
  (320, .union 1922 1604), (2384, .union 1924 67), (765, .union 1925 67), (765, .union 1926 67), (1635, .union 1936 67),
  (1841, .union 1944 67), (262, .union 1984 69), (462, .union 1984 1798), (438, .union 1988 67), (765, .union 2016 67),
  (11000, .known 2047), (6831, .known 2046), (6831, .known 2045), (8420, .known 2043), (10000, .known 2039),
  (10000, .known 2015), (122996, .fixed 67 true)]

def fiveTree32Node18 : ShapeUnsat 11 fiveTree32Shape fiveTree32Fix18 :=
  .leaf fiveTree32Combo18 (lpPass_from_binaryGeneric fiveTree32Shape (shapeKnown 11 fiveTree32Shape) fiveTree32Fix18
    fiveTree32Combo18 fiveTree32Slots fiveTree32Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree32Node18

end UnionClosedBoundary.FiniteMask
