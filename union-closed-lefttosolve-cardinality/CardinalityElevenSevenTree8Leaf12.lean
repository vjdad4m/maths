import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo12 : ShapeLPCombo 11 := [
  (10, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (20, .score 6), (22, .score 8), (22, .score 9), (113, .union 75 27), (110, .union 77 29),
  (54, .union 83 27), (27, .union 87 15), (49, .union 89 27), (105, .union 92 29), (44, .union 92 90),
  (48, .union 99 15), (15, .union 101 29), (38, .union 105 102), (38, .union 113 15), (15, .union 113 27),
  (15, .union 114 105), (192, .union 114 108), (71, .union 116 105), (93, .union 116 106), (55, .union 120 99),
  (4, .union 263 99), (87, .union 263 101), (51, .union 368 15), (16, .union 368 23), (58, .union 411 119),
  (115, .union 1537 30), (200, .union 1537 31), (272, .union 1537 91), (272, .union 1537 93), (144, .union 1537 94),
  (171, .union 1537 110), (144, .union 1537 111), (171, .union 1537 118), (171, .union 1537 122), (144, .union 1537 123),
  (171, .union 1537 124), (144, .union 1537 125), (395, .union 1537 126), (91, .union 1537 267), (91, .union 1537 269),
  (127, .union 1537 270), (91, .union 1537 275), (91, .union 1537 277), (127, .union 1537 278), (29, .union 1537 279),
  (91, .union 1537 281), (127, .union 1537 282), (29, .union 1537 283), (127, .union 1537 284), (29, .union 1537 285),
  (109, .union 1537 352), (32, .union 1537 353), (67, .union 1537 354), (67, .union 1537 356), (67, .union 1537 360),
  (93, .union 1537 387), (93, .union 1537 389), (113, .union 1537 390), (100, .union 1537 391), (93, .union 1537 393),
  (149, .union 1537 394), (63, .union 1537 395), (185, .union 1537 396), (28, .union 1537 397), (144, .union 1537 398),
  (25, .union 1537 399), (149, .union 1537 401), (180, .union 1537 402), (32, .union 1537 403), (185, .union 1537 404),
  (28, .union 1537 405), (144, .union 1537 406), (25, .union 1537 407), (185, .union 1537 408), (28, .union 1537 409),
  (144, .union 1537 410), (144, .union 1537 412), (109, .union 1537 448), (32, .union 1537 449), (67, .union 1537 450),
  (67, .union 1537 456), (67, .union 1537 464), (126, .union 1537 480), (186, .union 1537 481), (71, .union 1537 482),
  (71, .union 1537 484), (71, .union 1537 488), (71, .union 1537 496), (42, .union 1538 390), (72, .union 1538 397),
  (5, .union 1538 402), (72, .union 1538 409), (48, .union 1540 83), (25, .union 1540 113), (128, .union 1540 117),
  (82, .union 1541 109), (67, .union 1541 452), (57, .union 1542 78), (128, .union 1542 103), (43, .union 1543 85),
  (47, .union 1543 101), (10, .union 1543 121), (47, .union 1544 99), (21, .union 1544 102), (70, .union 1544 107),
  (62, .union 1544 113), (58, .union 1545 107), (91, .union 1545 121), (31, .union 1546 390), (36, .union 1546 394),
  (103, .union 1548 90), (21, .union 1548 102), (61, .union 1548 106), (7, .union 1549 71), (47, .union 1549 105),
  (46, .union 1549 109), (36, .union 1550 71), (12, .union 1550 102), (44, .union 1550 116), (52, .union 1550 120),
  (22, .union 1551 71), (3, .union 1551 77), (92, .union 1552 78), (93, .union 1552 86), (15, .union 1552 108),
  (128, .union 1553 115), (22, .union 1553 121), (49, .union 1554 71), (53, .union 1554 102), (53, .union 1554 106),
  (31, .union 1554 113), (12, .union 1555 83), (71, .union 1555 85), (17, .union 1555 99), (22, .union 1556 101),
  (63, .union 1556 102), (100, .union 1556 120), (56, .union 1558 387), (37, .union 1560 395), (68, .union 1560 403),
  (72, .union 1560 405), (56, .union 1561 389), (31, .union 1564 393), (25, .union 1565 393), (77, .union 1566 1537),
  (56, .union 1567 79), (56, .union 1567 86), (30, .union 1567 87), (65, .union 1567 89), (3, .union 1567 90),
  (5, .union 1567 121), (29, .union 1567 271), (73, .union 1567 286), (55, .union 1600 1547), (54, .union 1600 1562),
  (32, .union 1601 1557), (62, .union 1602 1557), (5, .union 1602 1560), (63, .union 1604 1539), (4, .union 1604 1563),
  (44, .union 1608 1539), (24, .union 1608 1562), (67, .union 1616 15), (45, .union 1632 23), (81, .union 1632 30),
  (27, .union 1633 23), (71, .union 1634 23), (71, .union 1636 30), (71, .union 1640 23), (9, .union 1648 1538),
  (62, .union 1648 1546), (88, .union 1792 1558), (3, .union 1792 1560), (9, .union 1793 1562), (45, .union 1794 1547),
  (45, .union 1796 1562), (42, .union 1800 1539), (3, .union 1800 1563), (25, .union 1808 1559), (20, .union 1808 1561),
  (21, .union 1920 414), (13, .union 1920 1563), (69, .union 1920 1564), (6, .union 1922 1557), (24, .union 1922 1561),
  (13, .union 1922 1562), (38, .union 1924 1546), (6, .union 1924 1563), (44, .union 1928 1564), (25, .union 1936 413),
  (19, .union 1936 1546), (56, .union 1937 414), (1100, .known 2047), (780, .known 2046), (864, .known 2045),
  (864, .known 2043), (864, .known 2039), (864, .known 2031), (1000, .known 2015), (1000, .known 1919),
  (145, .fixed 67 false), (145, .fixed 69 false), (173, .fixed 70 false), (145, .fixed 73 false), (173, .fixed 74 false),
  (173, .fixed 76 false), (145, .fixed 81 false), (173, .fixed 82 false), (173, .fixed 84 false), (173, .fixed 88 false),
  (127, .fixed 259 false), (127, .fixed 261 false), (155, .fixed 262 false), (127, .fixed 265 false), (155, .fixed 266 false),
  (155, .fixed 268 false), (127, .fixed 273 false), (155, .fixed 274 false), (155, .fixed 276 false), (155, .fixed 280 false),
  (236, .fixed 7 false), (236, .fixed 11 false), (236, .fixed 13 false), (264, .fixed 14 false), (236, .fixed 19 false),
  (236, .fixed 21 false), (264, .fixed 22 false), (236, .fixed 25 false), (264, .fixed 26 false), (264, .fixed 28 false),
  (190, .fixed 97 false), (218, .fixed 98 false), (218, .fixed 100 false), (218, .fixed 104 false), (218, .fixed 112 false),
  (172, .fixed 385 false), (200, .fixed 386 false), (200, .fixed 388 false), (200, .fixed 392 false), (200, .fixed 400 false),
  (36, .fixed 321 false), (63, .fixed 322 false), (63, .fixed 324 false), (63, .fixed 328 false), (63, .fixed 336 false),
  (7079, .fixed 1537 true)]

def sevenTree8Node12 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix12 :=
  .leaf sevenTree8Combo12 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix12
    sevenTree8Combo12 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node12

end UnionClosedBoundary.FiniteMask
