import CardinalityElevenEightTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def eightTree2Combo9 : ShapeLPCombo 11 := [
  (77, .score 0), (77, .score 1), (77, .score 2), (77, .score 3), (77, .score 4),
  (77, .score 5), (77, .score 6), (231, .score 8), (231, .score 9), (77, .union 79 55),
  (77, .union 387 47), (1231, .union 387 87), (231, .union 387 93), (1538, .union 390 93), (385, .union 393 91),
  (538, .union 393 107), (615, .union 393 109), (1154, .union 394 109), (385, .union 394 110), (1538, .union 396 117),
  (462, .union 401 94), (308, .union 401 122), (538, .union 402 59), (385, .union 402 61), (1308, .union 404 122),
  (231, .union 404 124), (462, .union 408 55), (1231, .union 417 55), (385, .union 424 95), (77, .union 424 118),
  (1385, .union 432 110), (308, .union 449 126), (462, .union 456 31), (538, .union 464 47), (77, .union 464 79),
  (538, .union 464 115), (923, .union 1539 31), (308, .union 1539 79), (308, .union 1539 119), (77, .union 1541 87),
  (769, .union 1541 121), (615, .union 1541 408), (154, .union 1542 408), (308, .union 1542 418), (1077, .union 1542 420),
  (615, .union 1543 94), (462, .union 1545 420), (1077, .union 1545 424), (1538, .union 1546 124), (923, .union 1549 118),
  (308, .union 1553 417), (1231, .union 1553 418), (1231, .union 1554 115), (154, .union 1554 122), (154, .union 1554 432),
  (923, .union 1555 103), (385, .union 1556 79), (1000, .union 1556 121), (923, .union 1557 62), (231, .union 1558 117),
  (77, .union 1560 63), (1154, .union 1560 389), (308, .union 1560 1543), (769, .union 1561 107), (385, .union 1562 449),
  (923, .union 1564 63), (846, .union 1569 449), (692, .union 1569 1558), (77, .union 1570 118), (1462, .union 1570 450),
  (923, .union 1571 79), (1385, .union 1572 91), (154, .union 1572 456), (923, .union 1573 456), (77, .union 1574 62),
  (846, .union 1574 103), (1154, .union 1576 47), (385, .union 1576 464), (231, .union 1577 61), (692, .union 1577 118),
  (692, .union 1578 94), (77, .union 1578 1541), (154, .union 1578 1556), (462, .union 1580 87), (462, .union 1580 107),
  (308, .union 1584 59), (1231, .union 1584 480), (615, .union 1585 61), (308, .union 1585 480), (385, .union 1586 31),
  (538, .union 1586 62), (385, .union 1588 61), (923, .union 1592 59), (77, .union 1601 123), (1000, .union 1601 125),
  (462, .union 1601 1550), (385, .union 1602 389), (154, .union 1602 1561), (154, .union 1603 126), (462, .union 1603 1548),
  (154, .union 1604 119), (769, .union 1604 401), (615, .union 1604 402), (1000, .union 1608 111), (538, .union 1608 1588),
  (615, .union 1609 452), (923, .union 1610 123), (923, .union 1616 1547), (462, .union 1616 1550), (769, .union 1617 1548),
  (538, .union 1618 119), (308, .union 1620 1609), (769, .union 1624 452), (154, .union 1624 1603), (538, .union 1632 126),
  (308, .union 1632 408), (538, .union 1632 1562), (308, .union 1633 1548), (615, .union 1633 1620), (923, .union 1634 1612),
  (615, .union 1636 95), (231, .union 1636 1618), (923, .union 1640 1605), (923, .union 1648 1606), (154, .union 1793 1618),
  (154, .union 1794 452), (154, .union 1796 1617), (154, .union 1800 1603), (154, .union 1808 1602), (154, .union 1824 1632),
  (154, .union 1856 1616), (846, .union 1920 1602), (77, .union 1921 61), (77, .union 1922 450), (77, .union 1924 61),
  (77, .union 1928 62), (77, .union 1936 62), (77, .union 1952 62), (77, .union 1984 1636), (11000, .known 2047),
  (8385, .known 2046), (8385, .known 2045), (8385, .known 2043), (8385, .known 2039), (8385, .known 2031),
  (8385, .known 2015), (8385, .known 1983), (10000, .known 1919), (2385, .fixed 7 false), (2385, .fixed 11 false),
  (2385, .fixed 13 false), (2385, .fixed 14 false), (2385, .fixed 19 false), (2385, .fixed 21 false), (2385, .fixed 22 false),
  (2385, .fixed 25 false), (2385, .fixed 26 false), (2385, .fixed 28 false), (2385, .fixed 35 false), (2385, .fixed 37 false),
  (2385, .fixed 38 false), (2385, .fixed 41 false), (2385, .fixed 42 false), (2385, .fixed 44 false), (2385, .fixed 49 false),
  (2385, .fixed 50 false), (2385, .fixed 52 false), (2385, .fixed 56 false), (2385, .fixed 67 false), (2385, .fixed 69 false),
  (2385, .fixed 70 false), (2385, .fixed 73 false), (2385, .fixed 74 false), (2385, .fixed 76 false), (2385, .fixed 81 false),
  (2385, .fixed 82 false), (2385, .fixed 84 false), (2385, .fixed 88 false), (2385, .fixed 97 false), (2385, .fixed 98 false),
  (2385, .fixed 100 false), (2385, .fixed 104 false), (2385, .fixed 112 false), (1308, .fixed 259 false), (1308, .fixed 261 false),
  (1308, .fixed 262 false), (1308, .fixed 265 false), (1308, .fixed 266 false), (1308, .fixed 268 false), (1308, .fixed 273 false),
  (1308, .fixed 274 false), (1308, .fixed 276 false), (1308, .fixed 280 false), (1308, .fixed 289 false), (1308, .fixed 290 false),
  (1308, .fixed 292 false), (1308, .fixed 296 false), (1308, .fixed 304 false), (1308, .fixed 321 false), (1308, .fixed 322 false),
  (1308, .fixed 324 false), (1308, .fixed 328 false), (1308, .fixed 336 false), (1308, .fixed 352 false), (1846, .fixed 385 false),
  (1846, .fixed 386 false), (1846, .fixed 388 false), (1846, .fixed 392 false), (1846, .fixed 400 false), (1846, .fixed 416 false),
  (1846, .fixed 448 false), (1846, .fixed 1537 false), (1846, .fixed 1538 false), (1846, .fixed 1540 false), (1846, .fixed 1544 false),
  (1846, .fixed 1552 false), (1846, .fixed 1568 false), (1846, .fixed 1600 false), (769, .fixed 1792 false), (2231, .fixed 15 false),
  (2231, .fixed 23 false), (2231, .fixed 27 false), (2231, .fixed 29 false), (2231, .fixed 30 false), (2231, .fixed 39 false),
  (2231, .fixed 43 false), (2231, .fixed 45 false), (2231, .fixed 46 false), (2231, .fixed 51 false), (2231, .fixed 53 false),
  (2231, .fixed 54 false), (2231, .fixed 57 false), (2231, .fixed 58 false), (2231, .fixed 60 false), (2231, .fixed 71 false),
  (2231, .fixed 75 false), (2231, .fixed 77 false), (2231, .fixed 78 false), (2231, .fixed 83 false), (2231, .fixed 85 false),
  (2231, .fixed 86 false), (2231, .fixed 89 false), (2231, .fixed 90 false), (2231, .fixed 92 false), (2231, .fixed 99 false),
  (2231, .fixed 101 false), (2231, .fixed 102 false), (2231, .fixed 105 false), (2231, .fixed 106 false), (2231, .fixed 108 false),
  (2231, .fixed 113 false), (2231, .fixed 114 false), (2231, .fixed 116 false), (2231, .fixed 120 false), (846, .fixed 263 false),
  (846, .fixed 267 false), (846, .fixed 269 false), (846, .fixed 270 false), (846, .fixed 275 false), (846, .fixed 277 false),
  (846, .fixed 278 false), (846, .fixed 281 false), (846, .fixed 282 false), (846, .fixed 284 false), (846, .fixed 291 false),
  (846, .fixed 293 false), (846, .fixed 294 false), (846, .fixed 297 false), (846, .fixed 298 false), (846, .fixed 300 false),
  (846, .fixed 305 false), (846, .fixed 306 false), (846, .fixed 308 false), (846, .fixed 312 false), (846, .fixed 323 false),
  (846, .fixed 325 false), (846, .fixed 326 false), (846, .fixed 329 false), (846, .fixed 330 false), (846, .fixed 332 false),
  (846, .fixed 337 false), (846, .fixed 338 false), (846, .fixed 340 false), (846, .fixed 344 false), (846, .fixed 353 false),
  (846, .fixed 354 false), (846, .fixed 356 false), (846, .fixed 360 false), (846, .fixed 368 false), (77, .fixed 271 false),
  (77, .fixed 279 false), (77, .fixed 283 false), (77, .fixed 285 false), (77, .fixed 286 false), (77, .fixed 295 false),
  (77, .fixed 299 false), (77, .fixed 301 false), (77, .fixed 302 false), (77, .fixed 307 false), (77, .fixed 309 false),
  (77, .fixed 310 false), (77, .fixed 313 false), (77, .fixed 314 false), (77, .fixed 316 false), (77, .fixed 327 false),
  (77, .fixed 331 false), (77, .fixed 333 false), (77, .fixed 334 false), (77, .fixed 339 false), (77, .fixed 341 false),
  (77, .fixed 342 false), (77, .fixed 345 false), (77, .fixed 346 false), (77, .fixed 348 false), (77, .fixed 355 false),
  (77, .fixed 357 false), (77, .fixed 358 false), (77, .fixed 361 false), (77, .fixed 362 false), (77, .fixed 364 false),
  (77, .fixed 369 false), (77, .fixed 370 false), (77, .fixed 372 false), (77, .fixed 376 false), (923, .fixed 391 false),
  (923, .fixed 395 false), (923, .fixed 397 false), (923, .fixed 398 false), (923, .fixed 403 false), (923, .fixed 405 false),
  (923, .fixed 406 false), (923, .fixed 409 false), (923, .fixed 410 false), (923, .fixed 412 false), (923, .fixed 419 false),
  (923, .fixed 421 false), (923, .fixed 422 false), (923, .fixed 425 false), (923, .fixed 426 false), (923, .fixed 428 false),
  (923, .fixed 433 false), (923, .fixed 434 false), (923, .fixed 436 false), (923, .fixed 440 false), (923, .fixed 451 false),
  (923, .fixed 453 false), (923, .fixed 454 false), (923, .fixed 457 false), (923, .fixed 458 false), (923, .fixed 460 false),
  (923, .fixed 465 false), (923, .fixed 466 false), (923, .fixed 468 false), (923, .fixed 472 false), (923, .fixed 481 false),
  (923, .fixed 482 false), (923, .fixed 484 false), (923, .fixed 488 false), (923, .fixed 496 false)]

def eightTree2Node9 : ShapeUnsat 11 eightTree2Shape eightTree2Fix9 :=
  .leaf eightTree2Combo9 (lpPass_from_elevenFast eightTree2Shape (shapeKnown 11 eightTree2Shape) eightTree2Fix9
    eightTree2Combo9 eightTree2Slots eightTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms eightTree2Node9

end UnionClosedBoundary.FiniteMask
