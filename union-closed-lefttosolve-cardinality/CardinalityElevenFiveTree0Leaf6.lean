import CardinalityElevenFiveTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree0Combo6 : ShapeLPCombo 11 := [
  (23, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (30, .score 5), (9, .score 7), (8, .score 9), (141, .union 97 7), (248, .union 97 14),
  (24, .union 97 15), (248, .union 97 22), (24, .union 97 23), (243, .union 97 26), (21, .union 97 27),
  (173, .union 97 28), (99, .union 97 29), (238, .union 97 30), (21, .union 98 28), (99, .union 102 25),
  (6, .union 108 19), (19, .union 122 97), (41, .union 385 108), (28, .union 385 118), (28, .union 385 124),
  (239, .union 386 97), (10, .union 386 112), (143, .union 387 97), (132, .union 388 97), (92, .union 388 106),
  (64, .union 388 120), (68, .union 389 97), (62, .union 389 98), (288, .union 390 97), (174, .union 392 97),
  (10, .union 392 98), (10, .union 393 19), (281, .union 394 97), (81, .union 395 97), (288, .union 396 97),
  (259, .union 398 97), (210, .union 400 97), (10, .union 400 104), (281, .union 402 97), (81, .union 403 97),
  (260, .union 404 97), (90, .union 405 97), (259, .union 406 97), (281, .union 408 97), (81, .union 409 97),
  (250, .union 410 97), (259, .union 412 97), (21, .union 480 13), (75, .union 480 23), (28, .union 480 110),
  (14, .union 483 15), (25, .union 483 21), (36, .union 483 25), (28, .union 483 120), (36, .union 488 97),
  (118, .union 1537 97), (63, .union 1537 112), (126, .union 1538 97), (33, .union 1538 386), (98, .union 1538 392),
  (32, .union 1538 401), (152, .union 1539 97), (71, .union 1540 27), (54, .union 1540 28), (92, .union 1540 114),
  (28, .union 1540 404), (49, .union 1540 483), (81, .union 1541 482), (45, .union 1541 488), (297, .union 1542 97),
  (38, .union 1543 97), (44, .union 1543 112), (19, .union 1543 401), (105, .union 1544 104), (99, .union 1544 116),
  (20, .union 1544 389), (32, .union 1544 401), (119, .union 1545 19), (33, .union 1545 385), (290, .union 1546 97),
  (57, .union 1547 97), (3, .union 1547 100), (32, .union 1547 385), (275, .union 1548 97), (9, .union 1548 98),
  (11, .union 1548 401), (60, .union 1549 97), (41, .union 1549 400), (270, .union 1550 97), (13, .union 1551 97),
  (112, .union 1552 11), (120, .union 1552 13), (58, .union 1552 397), (10, .union 1553 15), (32, .union 1553 397),
  (20, .union 1553 483), (90, .union 1553 484), (290, .union 1554 97), (57, .union 1555 97), (35, .union 1555 100),
  (297, .union 1556 97), (24, .union 1557 11), (38, .union 1557 97), (20, .union 1557 400), (19, .union 1557 1544),
  (270, .union 1558 97), (13, .union 1559 97), (290, .union 1560 97), (54, .union 1561 97), (38, .union 1561 100),
  (261, .union 1562 97), (233, .union 1563 97), (324, .union 1564 97), (152, .union 1565 97), (213, .union 1566 97),
  (22, .union 1632 15), (28, .union 1632 31), (70, .union 1632 391), (33, .union 1632 1541), (42, .union 1633 100),
  (91, .union 1634 393), (2, .union 1634 401), (81, .union 1635 496), (101, .union 1636 97), (13, .union 1638 1544),
  (197, .union 1640 97), (3, .union 1642 100), (4, .union 1644 112), (9, .union 1644 385), (30, .union 1648 15),
  (42, .union 1648 393), (19, .union 1648 480), (2, .union 1648 1548), (3, .union 1650 385), (13, .union 1652 401),
  (3, .union 1656 97), (254, .union 1920 97), (32, .union 1920 98), (20, .union 1920 100), (20, .union 1920 104),
  (13, .union 1920 112), (81, .union 1921 97), (53, .union 1921 108), (20, .union 1921 391), (356, .union 1922 97),
  (76, .union 1923 97), (332, .union 1924 97), (86, .union 1925 97), (286, .union 1926 97), (323, .union 1928 97),
  (109, .union 1929 97), (373, .union 1930 97), (286, .union 1932 97), (323, .union 1936 97), (76, .union 1937 97),
  (276, .union 1938 97), (314, .union 1940 97), (276, .union 1944 97), (76, .union 2016 97), (116, .union 2017 21),
  (33, .union 2017 401), (1100, .known 2047), (520, .known 2046), (843, .known 2045), (860, .known 2043),
  (843, .known 2039), (843, .known 2031), (13892, .fixed 97 true)]

def fiveTree0Node6 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix6 :=
  .leaf fiveTree0Combo6 (lpPass_from_binaryGeneric fiveTree0Shape (shapeKnown 11 fiveTree0Shape) fiveTree0Fix6
    fiveTree0Combo6 fiveTree0Slots fiveTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree0Node6

end UnionClosedBoundary.FiniteMask
