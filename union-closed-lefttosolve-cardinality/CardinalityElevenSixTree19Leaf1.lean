import CardinalityElevenSixTree19Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree19Combo1 : ShapeLPCombo 11 := [
  (5, .score 0), (5, .score 1), (5, .score 2), (23, .score 4), (23, .score 6),
  (23, .score 8), (17, .score 9), (19, .union 82 7), (44, .union 84 7), (77, .union 88 7),
  (48, .union 97 23), (22, .union 97 26), (22, .union 97 28), (29, .union 99 29), (22, .union 100 30),
  (75, .union 102 31), (35, .union 113 7), (83, .union 263 31), (64, .union 263 98), (11, .union 273 28),
  (44, .union 276 7), (28, .union 321 7), (11, .union 321 100), (35, .union 322 7), (19, .union 356 7),
  (22, .union 385 27), (15, .union 385 99), (22, .union 385 100), (9, .union 385 322), (76, .union 386 29),
  (7, .union 386 97), (22, .union 386 100), (22, .union 388 25), (18, .union 388 26), (4, .union 390 30),
  (104, .union 390 99), (41, .union 412 71), (12, .union 1537 116), (77, .union 1537 352), (42, .union 1537 353),
  (42, .union 1537 404), (77, .union 1537 448), (42, .union 1538 92), (33, .union 1538 273), (56, .union 1538 280),
  (42, .union 1538 281), (42, .union 1538 449), (35, .union 1538 482), (25, .union 1539 82), (42, .union 1539 90),
  (42, .union 1539 354), (42, .union 1539 401), (42, .union 1539 452), (71, .union 1539 480), (44, .union 1540 81),
  (77, .union 1540 112), (41, .union 1540 121), (44, .union 1540 274), (39, .union 1540 409), (6, .union 1540 482),
  (8, .union 1541 102), (1, .union 1541 124), (21, .union 1541 280), (42, .union 1541 282), (5, .union 1541 321),
  (44, .union 1541 324), (23, .union 1541 356), (77, .union 1541 400), (2, .union 1541 409), (42, .union 1541 450),
  (8, .union 1542 31), (9, .union 1542 89), (41, .union 1542 122), (42, .union 1542 402), (85, .union 1542 408),
  (41, .union 1542 481), (41, .union 1542 484), (33, .union 1543 89), (85, .union 1543 120), (39, .union 1543 124),
  (42, .union 1543 284), (8, .union 1543 391), (41, .union 1543 410), (14, .union 1543 480), (77, .union 1552 385),
  (44, .union 1552 386), (100, .union 1553 103), (100, .union 1554 391), (59, .union 1555 99), (100, .union 1556 390),
  (37, .union 1557 103), (23, .union 1557 391), (142, .union 1560 387), (54, .union 1561 103), (57, .union 1561 391),
  (111, .union 1562 102), (61, .union 1563 100), (111, .union 1564 101), (39, .union 1565 98), (5, .union 1565 101),
  (61, .union 1566 97), (79, .union 1600 25), (43, .union 1600 26), (100, .union 1601 389), (10, .union 1602 30),
  (7, .union 1602 113), (18, .union 1602 263), (65, .union 1602 387), (49, .union 1603 388), (24, .union 1604 27),
  (42, .union 1604 114), (3, .union 1605 29), (56, .union 1605 386), (59, .union 1606 385), (142, .union 1632 30),
  (30, .union 1633 116), (81, .union 1633 388), (34, .union 1634 28), (18, .union 1634 1565), (61, .union 1635 28),
  (108, .union 1636 389), (3, .union 1636 391), (26, .union 1637 28), (35, .union 1637 388), (18, .union 1638 23),
  (44, .union 1638 25), (122, .union 1792 26), (100, .union 1793 27), (100, .union 1794 29), (25, .union 1795 31),
  (34, .union 1795 1604), (100, .union 1796 23), (59, .union 1797 27), (59, .union 1798 1634), (125, .union 1920 71),
  (18, .union 1920 100), (3, .union 1921 27), (49, .union 1921 100), (59, .union 1921 1558), (29, .union 1922 30),
  (82, .union 1922 101), (51, .union 1923 28), (10, .union 1923 1603), (45, .union 1924 97), (42, .union 1924 98),
  (10, .union 1924 101), (14, .union 1924 102), (61, .union 1925 98), (61, .union 1926 25), (1100, .known 2047),
  (901, .known 2046), (901, .known 2045), (901, .known 2043), (1000, .known 2039), (1000, .known 2015),
  (1000, .known 1919), (173, .fixed 19 false), (173, .fixed 21 false), (173, .fixed 22 false), (173, .fixed 67 false),
  (173, .fixed 69 false), (173, .fixed 70 false), (173, .fixed 259 false), (173, .fixed 261 false), (173, .fixed 262 false)]

def sixTree19Node1 : ShapeUnsat 11 sixTree19Shape sixTree19Fix1 :=
  .leaf sixTree19Combo1 (lpPass_from_elevenFast sixTree19Shape (shapeKnown 11 sixTree19Shape) sixTree19Fix1
    sixTree19Combo1 sixTree19Slots sixTree19Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree19Node1

end UnionClosedBoundary.FiniteMask
