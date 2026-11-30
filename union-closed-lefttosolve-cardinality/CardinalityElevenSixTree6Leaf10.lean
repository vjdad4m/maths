import CardinalityElevenSixTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree6Combo10 : ShapeLPCombo 11 := [
  (15, .score 0), (15, .score 1), (5, .score 2), (7, .score 3), (5, .score 4),
  (30, .score 6), (12, .score 7), (11, .score 9), (88, .union 67 15), (61, .union 67 23),
  (123, .union 67 27), (52, .union 67 29), (168, .union 67 30), (84, .union 67 31), (46, .union 69 67),
  (46, .union 70 67), (35, .union 73 67), (35, .union 74 67), (107, .union 76 67), (46, .union 81 67),
  (46, .union 82 67), (117, .union 84 67), (72, .union 88 67), (76, .union 97 23), (5, .union 97 30),
  (13, .union 98 88), (123, .union 100 67), (140, .union 104 67), (1, .union 104 101), (14, .union 105 100),
  (31, .union 106 29), (123, .union 108 67), (152, .union 112 67), (11, .union 113 67), (137, .union 116 67),
  (123, .union 120 67), (84, .union 124 67), (97, .union 387 67), (64, .union 389 29), (147, .union 389 67),
  (14, .union 390 67), (38, .union 390 101), (3, .union 391 29), (76, .union 391 67), (197, .union 393 67),
  (15, .union 394 67), (62, .union 395 67), (289, .union 396 67), (175, .union 397 67), (164, .union 401 67),
  (147, .union 402 67), (208, .union 404 67), (54, .union 405 67), (179, .union 406 67), (289, .union 408 67),
  (175, .union 410 67), (287, .union 412 67), (197, .union 413 67), (133, .union 414 67), (104, .union 448 67),
  (74, .union 452 67), (56, .union 456 67), (25, .union 468 115), (119, .union 480 67), (79, .union 484 67),
  (62, .union 488 67), (79, .union 496 67), (75, .union 1539 67), (75, .union 1541 67), (45, .union 1541 102),
  (77, .union 1541 394), (60, .union 1542 67), (24, .union 1542 403), (138, .union 1542 405), (91, .union 1543 67),
  (32, .union 1545 67), (95, .union 1545 394), (64, .union 1545 402), (208, .union 1546 67), (75, .union 1547 67),
  (293, .union 1548 67), (7, .union 1548 114), (30, .union 1549 30), (33, .union 1549 98), (17, .union 1549 105),
  (87, .union 1549 390), (153, .union 1550 67), (15, .union 1551 100), (11, .union 1553 394), (175, .union 1553 398),
  (36, .union 1553 403), (221, .union 1554 67), (74, .union 1555 67), (218, .union 1556 67), (95, .union 1556 404),
  (205, .union 1557 67), (71, .union 1558 409), (74, .union 1558 464), (35, .union 1559 98), (280, .union 1560 67),
  (20, .union 1560 403), (166, .union 1561 67), (22, .union 1561 88), (35, .union 1562 15), (13, .union 1562 406),
  (104, .union 1562 409), (15, .union 1563 115), (300, .union 1564 67), (148, .union 1565 67), (148, .union 1566 67),
  (112, .union 1600 67), (69, .union 1604 67), (16, .union 1604 1562), (5, .union 1608 101), (17, .union 1608 1545),
  (49, .union 1608 1558), (21, .union 1612 1549), (65, .union 1616 29), (20, .union 1616 407), (38, .union 1620 401),
  (21, .union 1624 1562), (129, .union 1632 67), (92, .union 1636 67), (75, .union 1640 67), (92, .union 1648 67),
  (205, .union 1920 67), (34, .union 1920 113), (38, .union 1920 114), (19, .union 1920 1555), (65, .union 1921 67),
  (72, .union 1921 390), (35, .union 1921 1550), (11, .union 1921 1558), (183, .union 1922 67), (9, .union 1923 401),
  (295, .union 1924 67), (142, .union 1925 67), (142, .union 1926 67), (278, .union 1928 67), (122, .union 1929 67),
  (122, .union 1930 67), (255, .union 1932 67), (295, .union 1936 67), (142, .union 1937 67), (142, .union 1938 67),
  (370, .union 1940 67), (255, .union 1944 67), (59, .union 1945 121), (12, .union 1948 30), (78, .union 1948 92),
  (22, .union 1948 387), (4, .union 1948 456), (54, .union 1948 1539), (25, .union 1948 1541), (1, .union 1948 1543),
  (16, .union 1984 1948), (9, .union 2016 67), (1100, .known 2047), (681, .known 2046), (681, .known 2045),
  (895, .known 2043), (863, .known 2039), (895, .known 2031), (1000, .known 2015), (210, .fixed 385 false),
  (210, .fixed 386 false), (281, .fixed 388 false), (271, .fixed 392 false), (281, .fixed 400 false), (218, .fixed 1537 false),
  (218, .fixed 1538 false), (290, .fixed 1540 false), (279, .fixed 1544 false), (290, .fixed 1552 false), (152, .fixed 7 false),
  (142, .fixed 11 false), (213, .fixed 13 false), (213, .fixed 14 false), (152, .fixed 19 false), (224, .fixed 21 false),
  (224, .fixed 22 false), (213, .fixed 25 false), (213, .fixed 26 false), (285, .fixed 28 false), (11941, .fixed 67 true)]

def sixTree6Node10 : ShapeUnsat 11 sixTree6Shape sixTree6Fix10 :=
  .leaf sixTree6Combo10 (lpPass_from_elevenFast sixTree6Shape (shapeKnown 11 sixTree6Shape) sixTree6Fix10
    sixTree6Combo10 sixTree6Slots sixTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree6Node10

end UnionClosedBoundary.FiniteMask
