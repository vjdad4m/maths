import CardinalityElevenSevenTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree0Combo4 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (11, .score 6), (13, .score 7), (10, .score 9), (33, .union 45 27),
  (67, .union 51 29), (2, .union 71 60), (105, .union 75 60), (73, .union 1920 27), (107, .union 1920 85),
  (107, .union 1920 92), (75, .union 1921 45), (107, .union 1921 114), (38, .union 1921 116), (2, .union 1922 30),
  (107, .union 1922 101), (93, .union 1922 105), (2, .union 1923 27), (107, .union 1923 54), (107, .union 1924 89),
  (15, .union 1924 105), (51, .union 1924 106), (107, .union 1925 77), (2, .union 1925 108), (105, .union 1926 108),
  (107, .union 1928 46), (5, .union 1928 51), (107, .union 1928 113), (29, .union 1929 90), (107, .union 1930 99),
  (105, .union 1932 57), (4, .union 1932 1926), (56, .union 1936 106), (69, .union 1936 116), (95, .union 1936 120),
  (35, .union 1937 51), (105, .union 1938 30), (107, .union 1944 58), (2, .union 1944 1930), (2, .union 1952 75),
  (107, .union 1952 86), (107, .union 1952 102), (4, .union 1952 1938), (105, .union 1953 39), (105, .union 1954 71),
  (4, .union 1954 1953), (18, .union 1956 1922), (45, .union 1956 1940), (107, .union 1960 15), (2, .union 1960 1924),
  (107, .union 1968 23), (38, .union 1984 53), (2, .union 1984 57), (76, .union 1984 90), (13, .union 1984 120),
  (45, .union 1984 1929), (45, .union 1984 1956), (2, .union 1985 90), (45, .union 1985 1924), (62, .union 1985 1940),
  (2, .union 1986 39), (107, .union 1986 83), (35, .union 1988 1929), (75, .union 1988 1937), (107, .union 1992 43),
  (2, .union 1992 1968), (40, .union 2000 29), (69, .union 2000 53), (107, .union 2016 78), (2, .union 2016 1940),
  (1100, .known 2047), (771, .known 2046), (771, .known 2045), (771, .known 2043), (771, .known 2039),
  (771, .known 2031), (771, .known 2015), (771, .known 1983), (171, .fixed 7 false), (171, .fixed 11 false),
  (171, .fixed 13 false), (171, .fixed 14 false), (171, .fixed 19 false), (171, .fixed 21 false), (171, .fixed 22 false),
  (171, .fixed 25 false), (171, .fixed 26 false), (171, .fixed 28 false), (171, .fixed 35 false), (171, .fixed 37 false),
  (171, .fixed 38 false), (171, .fixed 41 false), (171, .fixed 42 false), (171, .fixed 44 false), (171, .fixed 49 false),
  (171, .fixed 50 false), (171, .fixed 52 false), (171, .fixed 56 false), (171, .fixed 67 false), (171, .fixed 69 false),
  (171, .fixed 70 false), (171, .fixed 73 false), (171, .fixed 74 false), (171, .fixed 76 false), (171, .fixed 81 false),
  (171, .fixed 82 false), (171, .fixed 84 false), (171, .fixed 88 false), (171, .fixed 97 false), (171, .fixed 98 false),
  (171, .fixed 100 false), (171, .fixed 104 false), (171, .fixed 112 false), (230, .fixed 385 false), (230, .fixed 386 false),
  (230, .fixed 388 false), (230, .fixed 392 false), (230, .fixed 400 false), (230, .fixed 416 false), (230, .fixed 448 false),
  (252, .fixed 1537 false), (252, .fixed 1538 false), (252, .fixed 1540 false), (252, .fixed 1544 false), (252, .fixed 1552 false),
  (252, .fixed 1568 false), (252, .fixed 1600 false), (92, .fixed 391 false), (92, .fixed 395 false), (92, .fixed 397 false),
  (92, .fixed 398 false), (92, .fixed 403 false), (92, .fixed 405 false), (92, .fixed 406 false), (92, .fixed 409 false),
  (92, .fixed 410 false), (92, .fixed 412 false), (92, .fixed 419 false), (92, .fixed 421 false), (92, .fixed 422 false),
  (92, .fixed 425 false), (92, .fixed 426 false), (92, .fixed 428 false), (92, .fixed 433 false), (92, .fixed 434 false),
  (92, .fixed 436 false), (92, .fixed 440 false), (92, .fixed 451 false), (92, .fixed 453 false), (92, .fixed 454 false),
  (92, .fixed 457 false), (92, .fixed 458 false), (92, .fixed 460 false), (92, .fixed 465 false), (92, .fixed 466 false),
  (92, .fixed 468 false), (92, .fixed 472 false), (92, .fixed 481 false), (92, .fixed 482 false), (92, .fixed 484 false),
  (92, .fixed 488 false), (92, .fixed 496 false), (128, .fixed 1543 false), (128, .fixed 1547 false), (128, .fixed 1549 false),
  (128, .fixed 1550 false), (128, .fixed 1555 false), (128, .fixed 1557 false), (128, .fixed 1558 false), (128, .fixed 1561 false),
  (128, .fixed 1562 false), (128, .fixed 1564 false), (128, .fixed 1571 false), (128, .fixed 1573 false), (128, .fixed 1574 false),
  (128, .fixed 1577 false), (128, .fixed 1578 false), (128, .fixed 1580 false), (128, .fixed 1585 false), (128, .fixed 1586 false),
  (128, .fixed 1588 false), (128, .fixed 1592 false), (128, .fixed 1603 false), (128, .fixed 1605 false), (128, .fixed 1606 false),
  (128, .fixed 1609 false), (128, .fixed 1610 false), (128, .fixed 1612 false), (128, .fixed 1617 false), (128, .fixed 1618 false),
  (128, .fixed 1620 false), (128, .fixed 1624 false), (128, .fixed 1633 false), (128, .fixed 1634 false), (128, .fixed 1636 false),
  (128, .fixed 1640 false), (128, .fixed 1648 false), (183, .fixed 387 false), (183, .fixed 389 false), (183, .fixed 390 false),
  (183, .fixed 393 false), (183, .fixed 394 false), (183, .fixed 396 false), (183, .fixed 401 false), (183, .fixed 402 false),
  (183, .fixed 404 false), (183, .fixed 408 false), (183, .fixed 417 false), (183, .fixed 418 false), (183, .fixed 420 false),
  (183, .fixed 424 false), (183, .fixed 432 false), (183, .fixed 449 false), (183, .fixed 450 false), (183, .fixed 452 false),
  (183, .fixed 456 false), (183, .fixed 464 false), (183, .fixed 480 false), (212, .fixed 1539 false), (212, .fixed 1541 false),
  (212, .fixed 1542 false), (212, .fixed 1545 false), (212, .fixed 1546 false), (212, .fixed 1548 false), (212, .fixed 1553 false),
  (212, .fixed 1554 false), (212, .fixed 1556 false), (212, .fixed 1560 false), (212, .fixed 1569 false), (212, .fixed 1570 false),
  (212, .fixed 1572 false), (212, .fixed 1576 false), (212, .fixed 1584 false), (212, .fixed 1601 false), (212, .fixed 1602 false),
  (212, .fixed 1604 false), (212, .fixed 1608 false), (212, .fixed 1616 false), (212, .fixed 1632 false)]

def sevenTree0Node4 : ShapeUnsat 11 sevenTree0Shape sevenTree0Fix4 :=
  .leaf sevenTree0Combo4 (lpPass_from_elevenFast sevenTree0Shape (shapeKnown 11 sevenTree0Shape) sevenTree0Fix4
    sevenTree0Combo4 sevenTree0Slots sevenTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree0Node4

end UnionClosedBoundary.FiniteMask
