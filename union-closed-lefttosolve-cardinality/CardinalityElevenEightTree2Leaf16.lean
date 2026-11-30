import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree2Combo16 : ShapeLPCombo 11 := [
  (4, .score 0), (4, .score 1), (4, .score 2), (4, .score 3), (4, .score 4),
  (4, .score 5), (4, .score 6), (39, .score 8), (34, .score 9), (45, .union 263 119),
  (45, .union 267 127), (45, .union 269 127), (45, .union 270 127), (45, .union 277 119), (3, .union 278 119),
  (45, .union 281 119), (45, .union 282 119), (5, .union 284 119), (45, .union 291 119), (45, .union 330 115),
  (39, .union 344 115), (13, .union 390 368), (9, .union 391 323), (22, .union 394 368), (19, .union 395 360),
  (34, .union 398 115), (9, .union 398 395), (26, .union 401 298), (1, .union 403 293), (25, .union 406 354),
  (9, .union 406 391), (12, .union 408 115), (13, .union 408 354), (9, .union 409 387), (43, .union 410 115),
  (9, .union 417 395), (39, .union 454 432), (29, .union 457 418), (14, .union 457 440), (43, .union 464 426),
  (43, .union 488 465), (46, .union 1539 402), (80, .union 1539 480), (80, .union 1541 389), (9, .union 1541 406),
  (80, .union 1542 396), (42, .union 1542 403), (4, .union 1542 454), (43, .union 1543 460), (45, .union 1545 275),
  (15, .union 1545 353), (43, .union 1545 397), (1, .union 1545 481), (45, .union 1546 338), (54, .union 1546 401),
  (28, .union 1546 424), (24, .union 1547 115), (43, .union 1547 482), (57, .union 1550 420), (43, .union 1550 422),
  (58, .union 1551 390), (8, .union 1553 284), (3, .union 1553 432), (80, .union 1553 449), (30, .union 1553 472),
  (5, .union 1553 481), (23, .union 1554 450), (57, .union 1555 450), (43, .union 1555 458), (41, .union 1556 418),
  (43, .union 1556 484), (26, .union 1557 360), (45, .union 1557 393), (29, .union 1557 440), (43, .union 1558 466),
  (34, .union 1559 402), (80, .union 1560 404), (45, .union 1561 337), (12, .union 1561 451), (43, .union 1561 496),
  (10, .union 1562 418), (43, .union 1562 433), (43, .union 1562 436), (43, .union 1563 425), (13, .union 1563 472),
  (43, .union 1564 412), (38, .union 1564 432), (43, .union 1566 468), (9, .union 1569 390), (80, .union 1569 456),
  (37, .union 1569 481), (23, .union 1570 420), (1, .union 1570 426), (42, .union 1570 1556), (57, .union 1570 1558),
  (4, .union 1570 1562), (43, .union 1571 293), (57, .union 1571 1543), (30, .union 1572 300), (52, .union 1572 424),
  (43, .union 1572 453), (1, .union 1572 1563), (43, .union 1573 419), (50, .union 1573 1549), (32, .union 1574 326),
  (58, .union 1574 1565), (7, .union 1574 1573), (23, .union 1576 332), (103, .union 1576 1554), (18, .union 1577 298),
  (45, .union 1577 308), (28, .union 1577 1549), (9, .union 1577 1566), (42, .union 1578 278), (58, .union 1578 394),
  (45, .union 1579 356), (13, .union 1579 393), (71, .union 1580 387), (25, .union 1580 391), (1, .union 1582 294),
  (45, .union 1582 340), (5, .union 1584 294), (43, .union 1584 421), (43, .union 1584 428), (31, .union 1584 451),
  (3, .union 1584 1574), (37, .union 1585 464), (46, .union 1585 1560), (5, .union 1585 1566), (45, .union 1586 329),
  (55, .union 1586 408), (13, .union 1588 115), (45, .union 1588 305), (15, .union 1588 325), (21, .union 1588 332),
  (22, .union 1589 297), (34, .union 1592 409), (11, .union 1592 1585), (38, .union 1607 306), (4, .union 1607 1580),
  (45, .union 1611 312), (7, .union 1611 1588), (7, .union 1611 1589), (52, .union 1613 115), (6, .union 1613 395),
  (58, .union 1619 1614), (15, .union 1621 300), (43, .union 1621 405), (3, .union 1622 115), (55, .union 1622 1592),
  (22, .union 1625 393), (16, .union 1625 1607), (23, .union 1626 297), (6, .union 1626 306), (27, .union 1628 115),
  (31, .union 1628 284), (29, .union 1635 353), (29, .union 1635 1626), (25, .union 1637 417), (32, .union 1637 1547),
  (58, .union 1638 115), (12, .union 1641 326), (45, .union 1641 417), (37, .union 1642 1541), (21, .union 1642 1625),
  (34, .union 1644 115), (24, .union 1644 1559), (35, .union 1649 323), (10, .union 1649 368), (13, .union 1649 1582),
  (39, .union 1650 294), (19, .union 1650 1564), (30, .union 1652 325), (6, .union 1652 344), (22, .union 1652 1545),
  (7, .union 1656 354), (22, .union 1656 1549), (30, .union 1656 1589), (358, .union 1792 15), (358, .union 1792 23),
  (358, .union 1792 27), (358, .union 1792 29), (358, .union 1792 30), (383, .union 1792 31), (358, .union 1792 39),
  (358, .union 1792 43), (358, .union 1792 45), (358, .union 1792 46), (383, .union 1792 47), (358, .union 1792 51),
  (358, .union 1792 53), (358, .union 1792 54), (383, .union 1792 55), (358, .union 1792 57), (358, .union 1792 58),
  (383, .union 1792 59), (358, .union 1792 60), (383, .union 1792 61), (383, .union 1792 62), (393, .union 1792 63),
  (358, .union 1792 71), (358, .union 1792 75), (358, .union 1792 77), (358, .union 1792 78), (383, .union 1792 79),
  (358, .union 1792 83), (358, .union 1792 85), (358, .union 1792 86), (383, .union 1792 87), (358, .union 1792 89),
  (358, .union 1792 90), (383, .union 1792 91), (358, .union 1792 92), (383, .union 1792 93), (383, .union 1792 94),
  (393, .union 1792 95), (358, .union 1792 99), (358, .union 1792 101), (358, .union 1792 102), (383, .union 1792 103),
  (358, .union 1792 105), (358, .union 1792 106), (383, .union 1792 107), (358, .union 1792 108), (383, .union 1792 109),
  (383, .union 1792 110), (393, .union 1792 111), (358, .union 1792 113), (358, .union 1792 114), (358, .union 1792 116),
  (383, .union 1792 117), (383, .union 1792 118), (358, .union 1792 120), (383, .union 1792 121), (383, .union 1792 122),
  (393, .union 1792 123), (383, .union 1792 124), (393, .union 1792 125), (393, .union 1792 126), (43, .union 1792 434),
  (80, .union 1792 452), (121, .union 1792 1575), (136, .union 1792 1581), (58, .union 1792 1587), (160, .union 1792 1590),
  (115, .union 1792 1593), (165, .union 1792 1594), (58, .union 1792 1596), (126, .union 1792 1601), (126, .union 1792 1602),
  (100, .union 1792 1603), (126, .union 1792 1604), (100, .union 1792 1605), (100, .union 1792 1606), (126, .union 1792 1608),
  (100, .union 1792 1609), (100, .union 1792 1610), (100, .union 1792 1612), (126, .union 1792 1616), (100, .union 1792 1617),
  (100, .union 1792 1618), (100, .union 1792 1620), (100, .union 1792 1624), (126, .union 1792 1632), (100, .union 1792 1633),
  (100, .union 1792 1634), (100, .union 1792 1636), (100, .union 1792 1640), (100, .union 1792 1648), (1100, .known 2047),
  (917, .known 2046), (917, .known 2045), (917, .known 2043), (917, .known 2039), (917, .known 2031),
  (917, .known 2015), (917, .known 1983), (1000, .known 1919), (317, .fixed 7 false), (317, .fixed 11 false),
  (317, .fixed 13 false), (317, .fixed 14 false), (317, .fixed 19 false), (317, .fixed 21 false), (317, .fixed 22 false),
  (317, .fixed 25 false), (317, .fixed 26 false), (317, .fixed 28 false), (317, .fixed 35 false), (317, .fixed 37 false),
  (317, .fixed 38 false), (317, .fixed 41 false), (317, .fixed 42 false), (317, .fixed 44 false), (317, .fixed 49 false),
  (317, .fixed 50 false), (317, .fixed 52 false), (317, .fixed 56 false), (317, .fixed 67 false), (317, .fixed 69 false),
  (317, .fixed 70 false), (317, .fixed 73 false), (317, .fixed 74 false), (317, .fixed 76 false), (317, .fixed 81 false),
  (317, .fixed 82 false), (317, .fixed 84 false), (317, .fixed 88 false), (317, .fixed 97 false), (317, .fixed 98 false),
  (317, .fixed 100 false), (317, .fixed 104 false), (317, .fixed 112 false), (73, .fixed 259 false), (73, .fixed 261 false),
  (73, .fixed 262 false), (73, .fixed 265 false), (73, .fixed 266 false), (73, .fixed 268 false), (73, .fixed 273 false),
  (73, .fixed 274 false), (73, .fixed 276 false), (73, .fixed 280 false), (73, .fixed 289 false), (73, .fixed 290 false),
  (73, .fixed 292 false), (73, .fixed 296 false), (73, .fixed 304 false), (73, .fixed 321 false), (73, .fixed 322 false),
  (73, .fixed 324 false), (73, .fixed 328 false), (73, .fixed 336 false), (73, .fixed 352 false), (101, .fixed 385 false),
  (101, .fixed 386 false), (101, .fixed 388 false), (101, .fixed 392 false), (101, .fixed 400 false), (101, .fixed 416 false),
  (101, .fixed 448 false), (137, .fixed 1537 false), (137, .fixed 1538 false), (137, .fixed 1540 false), (137, .fixed 1544 false),
  (137, .fixed 1552 false), (137, .fixed 1568 false), (137, .fixed 1600 false), (25860, .fixed 1792 true)]

def eightTree2Node16 : ShapeUnsat 11 eightTree2Shape eightTree2Fix16 :=
  .leaf eightTree2Combo16 (lpPass_from_elevenFast eightTree2Shape (shapeKnown 11 eightTree2Shape) eightTree2Fix16
    eightTree2Combo16 eightTree2Slots eightTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree2Node16

end UnionClosedBoundary.FiniteMask
