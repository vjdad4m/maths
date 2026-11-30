import CardinalityElevenFiveTree34Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree34Combo5 : ShapeLPCombo 11 := [
  (14, .score 0), (4, .score 1), (4, .score 2), (23, .score 4), (9, .score 5),
  (23, .score 7), (9, .score 8), (14, .score 9), (142, .union 145 7), (63, .union 145 39),
  (67, .union 145 49), (147, .union 145 50), (52, .union 145 51), (147, .union 145 52), (52, .union 145 53),
  (79, .union 145 54), (13, .union 145 55), (172, .union 145 56), (61, .union 145 57), (174, .union 145 58),
  (53, .union 145 59), (174, .union 145 60), (53, .union 145 61), (162, .union 145 62), (6, .union 145 63),
  (5, .union 146 49), (43, .union 146 54), (5, .union 148 49), (20, .union 148 54), (23, .union 148 57),
  (59, .union 161 145), (142, .union 166 145), (15, .union 185 150), (128, .union 263 145), (52, .union 273 145),
  (147, .union 274 145), (48, .union 275 145), (147, .union 276 145), (14, .union 278 145), (175, .union 289 145),
  (244, .union 290 145), (127, .union 291 145), (245, .union 292 145), (65, .union 293 145), (114, .union 293 162),
  (269, .union 294 145), (168, .union 295 145), (27, .union 304 23), (49, .union 304 291), (1, .union 305 145),
  (51, .union 308 7), (36, .union 308 23), (3, .union 308 145), (123, .union 312 145), (100, .union 314 145),
  (100, .union 316 145), (77, .union 385 145), (9, .union 386 145), (9, .union 387 161), (57, .union 388 145),
  (49, .union 389 164), (142, .union 390 145), (13, .union 391 145), (9, .union 400 145), (12, .union 401 39),
  (90, .union 416 145), (1, .union 417 290), (7, .union 418 279), (33, .union 420 23), (58, .union 420 145),
  (7, .union 448 23), (164, .union 448 145), (10, .union 449 161), (64, .union 449 278), (174, .union 450 145),
  (53, .union 451 145), (174, .union 452 145), (53, .union 453 145), (162, .union 454 145), (6, .union 455 145),
  (123, .union 480 145), (100, .union 482 145), (100, .union 484 145), (176, .union 1537 145), (31, .union 1537 304),
  (252, .union 1538 145), (24, .union 1538 273), (71, .union 1539 39), (52, .union 1539 165), (52, .union 1539 277),
  (43, .union 1539 387), (276, .union 1540 145), (36, .union 1541 145), (64, .union 1541 278), (31, .union 1541 388),
  (84, .union 1541 418), (4, .union 1541 449), (309, .union 1542 145), (4, .union 1543 145), (52, .union 1543 163),
  (91, .union 1543 306), (7, .union 1543 449), (1, .union 1552 308), (137, .union 1552 386), (41, .union 1553 145),
  (60, .union 1554 145), (33, .union 1556 162), (97, .union 1556 164), (1, .union 1556 275), (110, .union 1558 145),
  (237, .union 1568 145), (69, .union 1569 145), (3, .union 1569 389), (258, .union 1570 145), (155, .union 1571 145),
  (258, .union 1572 145), (155, .union 1573 145), (264, .union 1574 145), (198, .union 1575 145), (17, .union 1584 388),
  (63, .union 1584 1543), (47, .union 1586 145), (47, .union 1588 145), (87, .union 1592 145), (47, .union 1594 185),
  (47, .union 1596 145), (33, .union 1664 39), (102, .union 1664 263), (3, .union 1664 291), (41, .union 1665 388),
  (35, .union 1666 39), (96, .union 1666 1569), (56, .union 1668 7), (15, .union 1668 39), (3, .union 1668 275),
  (9, .union 1670 176), (7, .union 1670 185), (6, .union 1670 279), (17, .union 1670 416), (71, .union 1670 1554),
  (80, .union 1696 145), (47, .union 1698 145), (47, .union 1700 145), (237, .union 1792 145), (42, .union 1793 135),
  (69, .union 1793 145), (57, .union 1793 1668), (258, .union 1794 145), (155, .union 1795 145), (258, .union 1796 145),
  (155, .union 1797 145), (264, .union 1798 145), (127, .union 1799 145), (80, .union 1808 145), (47, .union 1810 145),
  (47, .union 1812 145), (207, .union 1824 145), (92, .union 1825 145), (202, .union 1826 145), (202, .union 1828 145),
  (183, .union 1830 145), (6, .union 1920 7), (61, .union 1920 135), (13, .union 1920 167), (47, .union 1922 145),
  (47, .union 1924 145), (87, .union 1984 145), (47, .union 1986 145), (47, .union 1988 145), (1100, .known 2047),
  (715, .known 2046), (924, .known 2045), (924, .known 2043), (1000, .known 2039), (1000, .known 1983),
  (117, .fixed 19 false), (117, .fixed 21 false), (186, .fixed 22 false), (215, .fixed 35 false), (215, .fixed 37 false),
  (285, .fixed 38 false), (117, .fixed 131 false), (117, .fixed 133 false), (186, .fixed 134 false), (215, .fixed 259 false),
  (215, .fixed 261 false), (285, .fixed 262 false), (11678, .fixed 145 true)]

def fiveTree34Node5 : ShapeUnsat 11 fiveTree34Shape fiveTree34Fix5 :=
  .leaf fiveTree34Combo5 (lpPass_from_binaryGeneric fiveTree34Shape (shapeKnown 11 fiveTree34Shape) fiveTree34Fix5
    fiveTree34Combo5 fiveTree34Slots fiveTree34Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree34Node5

end UnionClosedBoundary.FiniteMask
