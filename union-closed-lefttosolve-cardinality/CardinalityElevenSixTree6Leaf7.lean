import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo7 : ShapeLPCombo 11 := [
  (13, .score 0), (13, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (19, .score 6), (20, .score 7), (13, .score 9), (87, .union 387 15), (87, .union 387 23),
  (87, .union 387 27), (37, .union 387 29), (179, .union 387 30), (97, .union 387 99), (147, .union 387 101),
  (138, .union 387 102), (136, .union 387 105), (149, .union 387 106), (199, .union 387 108), (92, .union 387 110),
  (136, .union 387 113), (149, .union 387 114), (199, .union 387 116), (199, .union 387 120), (90, .union 387 121),
  (92, .union 387 122), (153, .union 387 124), (15, .union 389 29), (12, .union 390 30), (49, .union 393 117),
  (83, .union 394 109), (6, .union 395 109), (29, .union 396 107), (92, .union 396 118), (37, .union 398 117),
  (50, .union 401 77), (85, .union 401 86), (134, .union 402 92), (2, .union 402 117), (36, .union 405 90),
  (76, .union 406 85), (1, .union 406 117), (6, .union 409 89), (77, .union 410 89), (20, .union 412 75),
  (85, .union 412 78), (33, .union 412 83), (28, .union 449 29), (30, .union 450 394), (52, .union 452 27),
  (13, .union 452 403), (23, .union 456 394), (80, .union 464 29), (8, .union 468 103), (3, .union 480 29),
  (74, .union 480 397), (6, .union 481 396), (17, .union 481 398), (26, .union 482 15), (85, .union 484 393),
  (22, .union 496 390), (11, .union 1539 113), (105, .union 1539 387), (34, .union 1539 456), (11, .union 1541 102),
  (140, .union 1541 408), (34, .union 1541 409), (15, .union 1541 496), (43, .union 1542 408), (35, .union 1542 409),
  (15, .union 1542 452), (68, .union 1542 480), (92, .union 1543 387), (112, .union 1545 387), (87, .union 1545 488),
  (187, .union 1546 404), (52, .union 1547 23), (41, .union 1547 387), (133, .union 1548 387), (66, .union 1549 387),
  (2, .union 1549 484), (156, .union 1550 387), (11, .union 1553 105), (26, .union 1553 115), (22, .union 1553 405),
  (24, .union 1553 456), (179, .union 1554 387), (26, .union 1555 15), (25, .union 1555 29), (20, .union 1555 387),
  (22, .union 1555 398), (173, .union 1556 387), (78, .union 1556 389), (153, .union 1557 387), (7, .union 1558 395),
  (26, .union 1558 396), (51, .union 1558 496), (6, .union 1559 1551), (238, .union 1560 387), (13, .union 1560 391),
  (16, .union 1561 387), (41, .union 1561 389), (96, .union 1561 390), (70, .union 1562 387), (6, .union 1563 85),
  (217, .union 1564 387), (48, .union 1566 90), (93, .union 1601 387), (95, .union 1602 387), (145, .union 1604 387),
  (23, .union 1605 387), (26, .union 1606 387), (145, .union 1608 387), (23, .union 1609 387), (26, .union 1610 387),
  (87, .union 1612 387), (145, .union 1616 387), (21, .union 1617 103), (2, .union 1617 115), (26, .union 1618 387),
  (87, .union 1620 387), (87, .union 1624 387), (210, .union 1632 387), (102, .union 1633 387), (105, .union 1634 387),
  (166, .union 1636 387), (166, .union 1640 387), (166, .union 1648 387), (79, .union 1920 31), (72, .union 1920 1558),
  (46, .union 1920 1565), (5, .union 1921 71), (33, .union 1921 396), (15, .union 1921 405), (33, .union 1921 1566),
  (90, .union 1922 1548), (33, .union 1923 1565), (14, .union 1924 77), (106, .union 1924 387), (30, .union 1924 1549),
  (3, .union 1926 71), (46, .union 1928 387), (82, .union 1928 1553), (22, .union 1928 1554), (3, .union 1930 408),
  (7, .union 1932 390), (15, .union 1932 1546), (53, .union 1932 1549), (24, .union 1936 71), (12, .union 1936 75),
  (40, .union 1936 1542), (75, .union 1936 1562), (3, .union 1938 1549), (18, .union 1940 77), (28, .union 1940 387),
  (29, .union 1940 1548), (30, .union 1944 387), (33, .union 1944 1553), (12, .union 1944 1562), (21, .union 1984 387),
  (15, .union 2016 387), (1100, .known 2047), (727, .known 2046), (733, .known 2045), (849, .known 2043),
  (849, .known 2039), (849, .known 2031), (1000, .known 2015), (166, .fixed 385 false), (168, .fixed 386 false),
  (207, .fixed 388 false), (207, .fixed 392 false), (207, .fixed 400 false), (216, .fixed 1537 false), (218, .fixed 1538 false),
  (257, .fixed 1540 false), (257, .fixed 1544 false), (257, .fixed 1552 false), (170, .fixed 7 false), (170, .fixed 11 false),
  (208, .fixed 13 false), (210, .fixed 14 false), (170, .fixed 19 false), (208, .fixed 21 false), (210, .fixed 22 false),
  (208, .fixed 25 false), (210, .fixed 26 false), (249, .fixed 28 false), (87, .fixed 67 false), (126, .fixed 69 false),
  (127, .fixed 70 false), (126, .fixed 73 false), (127, .fixed 74 false), (166, .fixed 76 false), (126, .fixed 81 false),
  (127, .fixed 82 false), (166, .fixed 84 false), (166, .fixed 88 false), (176, .fixed 97 false), (178, .fixed 98 false),
  (216, .fixed 100 false), (216, .fixed 104 false), (216, .fixed 112 false), (124, .fixed 448 false), (174, .fixed 1600 false),
  (6313, .fixed 387 true)]

def sixTree6Node7 : ShapeUnsat 11 sixTree6Shape sixTree6Fix7 :=
  .leaf sixTree6Combo7 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix7
    sixTree6Combo7 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node7

end UnionClosedBoundary.FiniteMask
