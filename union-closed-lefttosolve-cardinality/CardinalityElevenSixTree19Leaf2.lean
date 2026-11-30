import CardinalityElevenSixTree19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree19Combo2 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (2, .score 2), (23, .score 4), (20, .score 6),
  (21, .score 8), (11, .score 9), (96, .union 67 19), (14, .union 69 21), (28, .union 69 25),
  (14, .union 70 22), (102, .union 70 25), (28, .union 70 28), (40, .union 71 23), (17, .union 81 23),
  (17, .union 82 7), (81, .union 84 19), (98, .union 88 19), (8, .union 89 19), (8, .union 90 19),
  (89, .union 92 19), (28, .union 97 21), (49, .union 97 26), (42, .union 97 28), (128, .union 98 19),
  (28, .union 98 22), (23, .union 98 28), (92, .union 100 19), (20, .union 102 28), (116, .union 102 29),
  (100, .union 103 19), (8, .union 113 30), (8, .union 114 29), (111, .union 120 19), (98, .union 124 19),
  (101, .union 259 19), (140, .union 261 19), (19, .union 261 21), (21, .union 262 19), (19, .union 262 22),
  (34, .union 262 28), (18, .union 263 70), (19, .union 276 31), (49, .union 276 100), (68, .union 280 7),
  (3, .union 281 99), (3, .union 282 99), (35, .union 321 7), (14, .union 322 7), (60, .union 324 7),
  (19, .union 324 25), (20, .union 324 28), (134, .union 386 19), (108, .union 387 30), (126, .union 388 19),
  (34, .union 388 21), (23, .union 388 29), (9, .union 388 101), (76, .union 389 27), (26, .union 389 28),
  (47, .union 389 31), (6, .union 390 26), (44, .union 390 30), (73, .union 391 19), (7, .union 391 28),
  (3, .union 391 99), (8, .union 400 25), (8, .union 400 26), (87, .union 1537 112), (31, .union 1537 450),
  (127, .union 1537 480), (85, .union 1538 284), (9, .union 1538 352), (3, .union 1538 402), (85, .union 1538 404),
  (33, .union 1538 448), (69, .union 1539 352), (126, .union 1539 484), (3, .union 1540 67), (32, .union 1540 99),
  (13, .union 1540 273), (13, .union 1540 274), (9, .union 1540 276), (26, .union 1540 280), (21, .union 1540 322),
  (31, .union 1540 354), (3, .union 1540 389), (40, .union 1540 400), (3, .union 1540 401), (54, .union 1540 408),
  (8, .union 1540 480), (26, .union 1540 481), (37, .union 1541 352), (31, .union 1541 353), (113, .union 1541 356),
  (67, .union 1541 448), (31, .union 1541 449), (12, .union 1542 101), (11, .union 1542 391), (8, .union 1542 400),
  (26, .union 1542 408), (92, .union 1542 412), (16, .union 1542 448), (113, .union 1542 452), (72, .union 1543 19),
  (41, .union 1543 386), (26, .union 1543 408), (26, .union 1543 482), (9, .union 1552 27), (120, .union 1552 69),
  (33, .union 1552 100), (44, .union 1553 101), (47, .union 1553 388), (61, .union 1554 390), (30, .union 1554 400),
  (29, .union 1556 101), (59, .union 1556 102), (84, .union 1556 262), (69, .union 1557 100), (74, .union 1558 390),
  (175, .union 1560 385), (4, .union 1560 390), (8, .union 1561 26), (68, .union 1561 263), (24, .union 1561 1538),
  (100, .union 1562 101), (90, .union 1564 19), (51, .union 1564 71), (2, .union 1564 390), (40, .union 1565 116),
  (38, .union 1565 389), (42, .union 1566 97), (36, .union 1566 116), (184, .union 1600 19), (19, .union 1601 19),
  (87, .union 1601 26), (13, .union 1601 116), (28, .union 1602 7), (90, .union 1602 19), (8, .union 1603 19),
  (201, .union 1604 19), (83, .union 1605 19), (9, .union 1605 29), (11, .union 1605 112), (5, .union 1605 1557),
  (108, .union 1606 19), (14, .union 1616 1540), (6, .union 1624 19), (222, .union 1632 19), (89, .union 1633 19),
  (45, .union 1633 21), (44, .union 1634 19), (79, .union 1634 22), (11, .union 1634 29), (234, .union 1636 19),
  (118, .union 1637 19), (98, .union 1638 19), (21, .union 1638 28), (6, .union 1648 1538), (180, .union 1792 19),
  (114, .union 1793 19), (14, .union 1794 19), (7, .union 1794 30), (37, .union 1794 1543), (56, .union 1794 1564),
  (2, .union 1795 1540), (196, .union 1796 19), (102, .union 1797 19), (102, .union 1798 19), (9, .union 1808 1540),
  (37, .union 1856 19), (34, .union 1888 19), (122, .union 1920 19), (6, .union 1920 23), (17, .union 1920 97),
  (72, .union 1920 99), (113, .union 1921 19), (15, .union 1921 1560), (128, .union 1922 19), (228, .union 1924 19),
  (114, .union 1925 19), (111, .union 1926 19), (34, .union 1984 19), (31, .union 2016 19), (1100, .known 2047),
  (759, .known 2046), (759, .known 2045), (949, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (1000, .known 1919), (4752, .fixed 19 true)]

def sixTree19Node2 : ShapeUnsat 11 sixTree19Shape sixTree19Fix2 :=
  .leaf sixTree19Combo2 (lpPass_from_elevenFast sixTree19Shape (shapeKnown 11 sixTree19Shape) sixTree19Fix2
    sixTree19Combo2 sixTree19Slots sixTree19Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree19Node2

end UnionClosedBoundary.FiniteMask
