import CardinalityElevenSevenTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree8Combo8 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (20, .score 6), (20, .score 8), (17, .score 9), (8, .union 79 30), (34, .union 101 31),
  (6, .union 106 29), (8, .union 271 118), (8, .union 285 30), (1, .union 387 91), (106, .union 389 116),
  (20, .union 390 116), (100, .union 390 122), (41, .union 391 116), (59, .union 391 368), (166, .union 393 113),
  (28, .union 394 106), (100, .union 395 29), (45, .union 396 108), (100, .union 396 109), (21, .union 396 117),
  (29, .union 397 108), (71, .union 397 117), (100, .union 401 103), (8, .union 401 117), (20, .union 401 120),
  (130, .union 402 120), (82, .union 403 99), (17, .union 403 120), (1, .union 403 121), (166, .union 404 114),
  (51, .union 405 121), (8, .union 408 93), (100, .union 409 101), (33, .union 410 101), (27, .union 412 23),
  (4, .union 412 106), (59, .union 449 408), (49, .union 450 405), (10, .union 450 408), (21, .union 456 15),
  (1, .union 456 401), (16, .union 482 456), (45, .union 482 464), (7, .union 488 27), (100, .union 1539 110),
  (92, .union 1539 118), (144, .union 1541 102), (48, .union 1541 105), (77, .union 1542 105), (99, .union 1542 106),
  (8, .union 1542 279), (8, .union 1542 283), (42, .union 1543 105), (29, .union 1543 106), (59, .union 1543 360),
  (100, .union 1545 107), (92, .union 1545 108), (47, .union 1546 390), (89, .union 1546 408), (56, .union 1546 480),
  (100, .union 1547 124), (31, .union 1547 410), (8, .union 1548 389), (43, .union 1548 406), (59, .union 1548 452),
  (69, .union 1549 412), (62, .union 1549 484), (97, .union 1550 394), (41, .union 1553 394), (18, .union 1553 1550),
  (22, .union 1554 102), (57, .union 1555 406), (37, .union 1555 1548), (7, .union 1556 91), (100, .union 1556 115),
  (62, .union 1557 481), (59, .union 1558 354), (22, .union 1558 356), (49, .union 1558 389), (20, .union 1559 356),
  (37, .union 1560 401), (14, .union 1560 464), (79, .union 1560 480), (62, .union 1560 496), (31, .union 1561 387),
  (100, .union 1561 398), (8, .union 1562 94), (1, .union 1562 118), (21, .union 1562 456), (36, .union 1563 402),
  (59, .union 1564 353), (17, .union 1564 356), (55, .union 1564 488), (36, .union 1565 410), (36, .union 1566 1555),
  (69, .union 1601 1557), (85, .union 1602 1553), (85, .union 1604 1562), (79, .union 1608 23), (6, .union 1608 30),
  (85, .union 1616 27), (22, .union 1632 27), (135, .union 1632 387), (3, .union 1632 389), (92, .union 1633 30),
  (45, .union 1634 1548), (48, .union 1634 1553), (92, .union 1640 1554), (92, .union 1648 29), (85, .union 1793 1556),
  (85, .union 1794 30), (36, .union 1796 1551), (16, .union 1796 1559), (17, .union 1796 1562), (15, .union 1796 1601),
  (85, .union 1800 15), (85, .union 1808 99), (105, .union 1920 31), (8, .union 1920 87), (48, .union 1920 121),
  (15, .union 1921 1550), (77, .union 1921 1554), (85, .union 1922 27), (8, .union 1922 286), (92, .union 1924 1636),
  (92, .union 1928 23), (92, .union 1936 15), (1100, .known 2047), (824, .known 2046), (824, .known 2045),
  (824, .known 2043), (824, .known 2039), (824, .known 2031), (1000, .known 2015), (1000, .known 1919),
  (141, .fixed 67 false), (141, .fixed 69 false), (141, .fixed 70 false), (141, .fixed 73 false), (141, .fixed 74 false),
  (141, .fixed 76 false), (141, .fixed 81 false), (141, .fixed 82 false), (141, .fixed 84 false), (141, .fixed 88 false),
  (141, .fixed 259 false), (141, .fixed 261 false), (141, .fixed 262 false), (141, .fixed 265 false), (141, .fixed 266 false),
  (141, .fixed 268 false), (141, .fixed 273 false), (141, .fixed 274 false), (141, .fixed 276 false), (141, .fixed 280 false),
  (224, .fixed 7 false), (224, .fixed 11 false), (224, .fixed 13 false), (224, .fixed 14 false), (224, .fixed 19 false),
  (224, .fixed 21 false), (224, .fixed 22 false), (224, .fixed 25 false), (224, .fixed 26 false), (224, .fixed 28 false),
  (199, .fixed 97 false), (199, .fixed 98 false), (199, .fixed 100 false), (199, .fixed 104 false), (199, .fixed 112 false),
  (199, .fixed 385 false), (199, .fixed 386 false), (199, .fixed 388 false), (199, .fixed 392 false), (199, .fixed 400 false),
  (57, .fixed 321 false), (57, .fixed 322 false), (57, .fixed 324 false), (57, .fixed 328 false), (57, .fixed 336 false),
  (219, .fixed 1537 false), (219, .fixed 1538 false), (219, .fixed 1540 false), (219, .fixed 1544 false), (219, .fixed 1552 false),
  (116, .fixed 352 false), (116, .fixed 448 false), (136, .fixed 1600 false), (136, .fixed 1792 false), (91, .fixed 71 false),
  (91, .fixed 75 false), (91, .fixed 77 false), (91, .fixed 78 false), (91, .fixed 83 false), (91, .fixed 85 false),
  (91, .fixed 86 false), (91, .fixed 89 false), (91, .fixed 90 false), (91, .fixed 92 false), (91, .fixed 263 false),
  (91, .fixed 267 false), (91, .fixed 269 false), (91, .fixed 270 false), (91, .fixed 275 false), (91, .fixed 277 false),
  (91, .fixed 278 false), (91, .fixed 281 false), (91, .fixed 282 false), (91, .fixed 284 false)]

def sevenTree8Node8 : ShapeUnsat 11 sevenTree8Shape sevenTree8Fix8 :=
  .leaf sevenTree8Combo8 (lpPass_from_elevenFast sevenTree8Shape (shapeKnown 11 sevenTree8Shape) sevenTree8Fix8
    sevenTree8Combo8 sevenTree8Slots sevenTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree8Node8

end UnionClosedBoundary.FiniteMask
