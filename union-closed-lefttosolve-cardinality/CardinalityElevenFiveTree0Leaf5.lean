import CardinalityElevenFiveTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree0Combo5 : ShapeLPCombo 11 := [
  (19, .score 0), (17, .score 1), (17, .score 2), (8, .score 3), (9, .score 4),
  (9, .score 5), (10, .score 7), (11, .score 9), (152, .union 25 7), (21, .union 27 7),
  (91, .union 99 7), (52, .union 101 28), (177, .union 105 7), (15, .union 106 7), (14, .union 107 7),
  (14, .union 109 7), (57, .union 113 7), (51, .union 113 106), (177, .union 114 7), (111, .union 120 7),
  (14, .union 120 118), (106, .union 121 7), (119, .union 122 7), (60, .union 124 7), (58, .union 124 113),
  (80, .union 387 7), (10, .union 387 108), (13, .union 389 7), (18, .union 389 28), (101, .union 390 120),
  (26, .union 393 110), (177, .union 394 116), (13, .union 395 7), (186, .union 396 7), (22, .union 398 7),
  (166, .union 401 7), (70, .union 402 7), (106, .union 402 393), (1, .union 404 113), (3, .union 404 398),
  (1, .union 406 108), (209, .union 408 7), (105, .union 409 7), (84, .union 410 7), (81, .union 412 22),
  (24, .union 412 389), (12, .union 412 406), (149, .union 480 7), (20, .union 480 120), (106, .union 481 106),
  (17, .union 481 120), (70, .union 482 7), (1, .union 482 117), (15, .union 482 481), (67, .union 484 7),
  (25, .union 484 410), (15, .union 484 481), (304, .union 488 7), (124, .union 490 7), (253, .union 504 7),
  (80, .union 1539 480), (80, .union 1541 480), (10, .union 1542 108), (53, .union 1542 408), (47, .union 1545 7),
  (24, .union 1545 29), (95, .union 1545 404), (176, .union 1546 496), (176, .union 1548 7), (13, .union 1550 7),
  (12, .union 1553 13), (90, .union 1553 28), (1, .union 1553 106), (41, .union 1553 500), (84, .union 1554 7),
  (58, .union 1554 404), (23, .union 1554 481), (166, .union 1556 7), (113, .union 1560 7), (10, .union 1560 101),
  (89, .union 1560 492), (41, .union 1560 498), (92, .union 1561 7), (105, .union 1562 7), (105, .union 1564 7),
  (81, .union 1632 13), (85, .union 1632 19), (12, .union 1632 22), (3, .union 1632 27), (35, .union 1632 30),
  (30, .union 1632 101), (32, .union 1632 393), (4, .union 1632 482), (116, .union 1633 7), (58, .union 1633 108),
  (187, .union 1634 7), (160, .union 1636 26), (13, .union 1636 397), (292, .union 1640 7), (83, .union 1641 7),
  (11, .union 1641 21), (109, .union 1642 7), (109, .union 1644 482), (278, .union 1648 7), (1, .union 1648 115),
  (65, .union 1649 7), (14, .union 1649 1636), (94, .union 1650 7), (66, .union 1652 7), (28, .union 1652 1542),
  (218, .union 1656 7), (224, .union 1920 7), (27, .union 1920 11), (16, .union 1920 492), (50, .union 1920 498),
  (81, .union 1921 7), (74, .union 1921 496), (18, .union 1921 498), (101, .union 1922 102), (68, .union 1922 500),
  (109, .union 1924 489), (19, .union 1924 492), (41, .union 1924 496), (16, .union 1924 1922), (290, .union 1928 7),
  (93, .union 1929 484), (88, .union 1930 7), (20, .union 1930 1632), (108, .union 1932 7), (259, .union 1936 7),
  (9, .union 1936 394), (9, .union 1936 410), (78, .union 1937 7), (88, .union 1938 7), (5, .union 1938 1632),
  (80, .union 1940 7), (13, .union 1940 1632), (217, .union 1944 7), (314, .union 2016 7), (76, .union 2017 7),
  (97, .union 2018 7), (93, .union 2020 7), (66, .union 2024 11), (101, .union 2024 14), (15, .union 2024 106),
  (12, .union 2024 393), (19, .union 2024 404), (11, .union 2024 481), (11, .union 2024 1553), (74, .union 2032 21),
  (109, .union 2032 108), (36, .union 2032 389), (1100, .known 2047), (610, .known 2046), (634, .known 2045),
  (634, .known 2043), (835, .known 2039), (811, .known 2031), (204, .fixed 97 false), (212, .fixed 98 false),
  (212, .fixed 100 false), (279, .fixed 104 false), (271, .fixed 112 false), (203, .fixed 385 false), (211, .fixed 386 false),
  (211, .fixed 388 false), (278, .fixed 392 false), (270, .fixed 400 false), (195, .fixed 1537 false), (203, .fixed 1538 false),
  (203, .fixed 1540 false), (270, .fixed 1544 false), (262, .fixed 1552 false), (7501, .fixed 7 true)]

def fiveTree0Node5 : ShapeUnsat 11 fiveTree0Shape fiveTree0Fix5 :=
  .leaf fiveTree0Combo5 (lpPass_from_binaryGeneric fiveTree0Shape (shapeKnown 11 fiveTree0Shape) fiveTree0Fix5
    fiveTree0Combo5 fiveTree0Slots fiveTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree0Node5

end UnionClosedBoundary.FiniteMask
