import CardinalityElevenFiveTree34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree34Combo4 : ShapeLPCombo 11 := [
  (10, .score 0), (5, .score 1), (5, .score 2), (20, .score 4), (20, .score 5),
  (12, .score 7), (11, .score 8), (15, .score 9), (80, .union 39 23), (71, .union 56 7),
  (33, .union 62 49), (203, .union 135 49), (68, .union 147 49), (68, .union 149 49), (56, .union 150 49),
  (19, .union 150 50), (36, .union 150 54), (68, .union 163 49), (68, .union 165 49), (26, .union 184 49),
  (207, .union 263 49), (73, .union 275 49), (73, .union 277 49), (14, .union 279 49), (73, .union 291 49),
  (73, .union 293 49), (13, .union 294 49), (18, .union 295 49), (31, .union 312 49), (165, .union 385 49),
  (199, .union 386 49), (138, .union 387 49), (130, .union 388 49), (149, .union 389 49), (192, .union 390 49),
  (111, .union 391 49), (14, .union 401 49), (58, .union 404 49), (55, .union 416 7), (38, .union 416 49),
  (1, .union 416 50), (237, .union 448 49), (241, .union 450 49), (95, .union 451 49), (241, .union 452 49),
  (95, .union 453 49), (224, .union 454 49), (122, .union 455 49), (29, .union 464 49), (60, .union 466 49),
  (60, .union 468 49), (7, .union 481 39), (44, .union 1537 56), (29, .union 1537 58), (12, .union 1537 151),
  (12, .union 1537 167), (67, .union 1537 278), (60, .union 1537 484), (77, .union 1538 52), (54, .union 1538 166),
  (5, .union 1538 279), (94, .union 1538 400), (29, .union 1538 418), (201, .union 1539 49), (24, .union 1539 464),
  (202, .union 1540 49), (57, .union 1540 50), (30, .union 1541 166), (57, .union 1541 294), (18, .union 1541 304),
  (8, .union 1541 449), (53, .union 1541 464), (60, .union 1541 482), (269, .union 1542 49), (50, .union 1543 278),
  (107, .union 1543 480), (26, .union 1552 57), (85, .union 1552 60), (25, .union 1552 176), (15, .union 1553 57),
  (76, .union 1553 453), (28, .union 1554 166), (16, .union 1554 304), (58, .union 1554 420), (10, .union 1555 49),
  (10, .union 1556 58), (58, .union 1556 402), (7, .union 1556 465), (7, .union 1557 49), (81, .union 1558 49),
  (32, .union 1568 7), (6, .union 1568 176), (47, .union 1568 294), (69, .union 1568 388), (46, .union 1569 58),
  (45, .union 1569 449), (134, .union 1570 449), (15, .union 1571 49), (11, .union 1571 387), (14, .union 1571 417),
  (17, .union 1572 49), (29, .union 1572 418), (76, .union 1572 451), (12, .union 1572 1558), (1, .union 1573 304),
  (10, .union 1574 449), (18, .union 1574 1552), (213, .union 1664 49), (40, .union 1665 39), (22, .union 1665 49),
  (39, .union 1665 1573), (65, .union 1665 1574), (210, .union 1666 49), (133, .union 1667 49), (210, .union 1668 49),
  (133, .union 1669 49), (186, .union 1670 49), (78, .union 1671 49), (76, .union 1680 49), (104, .union 1682 49),
  (76, .union 1696 7), (22, .union 1698 1556), (22, .union 1700 1557), (216, .union 1792 49), (46, .union 1793 23),
  (55, .union 1793 49), (32, .union 1793 1554), (38, .union 1793 1556), (215, .union 1794 49), (139, .union 1795 49),
  (215, .union 1796 49), (139, .union 1797 49), (192, .union 1798 49), (85, .union 1799 49), (33, .union 1808 49),
  (48, .union 1808 1543), (28, .union 1810 49), (28, .union 1812 49), (18, .union 1824 7), (30, .union 1824 1555),
  (11, .union 1824 1557), (22, .union 1824 1684), (28, .union 1826 49), (28, .union 1828 49), (157, .union 1920 49),
  (67, .union 1921 49), (121, .union 1922 49), (121, .union 1924 49), (180, .union 1984 49), (71, .union 1985 49),
  (133, .union 1986 49), (133, .union 1988 49), (1100, .known 2047), (785, .known 2046), (886, .known 2045),
  (886, .known 2043), (1000, .known 2039), (1000, .known 1983), (148, .fixed 19 false), (148, .fixed 21 false),
  (181, .fixed 22 false), (148, .fixed 35 false), (148, .fixed 37 false), (181, .fixed 38 false), (207, .fixed 131 false),
  (207, .fixed 133 false), (240, .fixed 134 false), (210, .fixed 259 false), (210, .fixed 261 false), (244, .fixed 262 false),
  (102, .fixed 145 false), (136, .fixed 146 false), (136, .fixed 148 false), (102, .fixed 161 false), (136, .fixed 162 false),
  (136, .fixed 164 false), (106, .fixed 273 false), (140, .fixed 274 false), (140, .fixed 276 false), (106, .fixed 289 false),
  (140, .fixed 290 false), (140, .fixed 292 false), (8271, .fixed 49 true)]

def fiveTree34Node4 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix4 :=
  .leaf fiveTree34Combo4 (lpPass_from_binaryGeneric fiveTree34Shape (shapeKnown 11 fiveTree34Shape) fiveTree34Fix4
    fiveTree34Combo4 fiveTree34Slots fiveTree34Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree34Node4

end UnionClosedBoundary.FiniteMask
