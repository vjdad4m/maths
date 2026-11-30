import CardinalityElevenSevenTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree6Combo8 : ShapeLPCombo 11 := [
  (81963, .score 0), (81963, .score 1), (81963, .score 2), (81963, .score 3), (81963, .score 4),
  (81963, .score 5), (130085, .score 7), (162486, .score 8), (215648, .score 9), (891516, .union 387 46),
  (65034, .union 389 46), (305290, .union 393 47), (891516, .union 394 47), (236535, .union 396 23), (891516, .union 402 55),
  (76923, .union 403 53), (185251, .union 404 51), (249588, .union 404 55), (456677, .union 404 57), (74218, .union 405 39),
  (76923, .union 406 53), (891516, .union 408 54), (76923, .union 412 46), (76923, .union 419 398), (827558, .union 420 23),
  (76923, .union 421 53), (76923, .union 422 53), (213740, .union 424 55), (76923, .union 434 53), (76923, .union 440 53),
  (1492016, .union 449 31), (137171, .union 449 55), (1448584, .union 450 29), (233952, .union 451 57), (684820, .union 453 59),
  (127635, .union 454 57), (1242684, .union 456 51), (51861, .union 457 27), (327853, .union 458 30), (650667, .union 458 54),
  (431584, .union 460 54), (546936, .union 460 57), (1022328, .union 464 27), (606859, .union 464 63), (593124, .union 466 39),
  (677064, .union 468 58), (978520, .union 472 30), (978520, .union 482 58), (120967, .union 484 23), (978520, .union 488 46),
  (978520, .union 496 60), (1117058, .union 1539 45), (76923, .union 1539 409), (76923, .union 1539 425), (1468677, .union 1541 62),
  (76923, .union 1541 426), (65524, .union 1542 23), (826482, .union 1542 389), (76923, .union 1542 433), (293700, .union 1542 453),
  (335914, .union 1543 60), (76923, .union 1543 397), (118800, .union 1545 390), (76923, .union 1545 410), (891516, .union 1545 418),
  (734885, .union 1546 60), (23339, .union 1546 62), (45362, .union 1546 452), (386502, .union 1546 456), (389166, .union 1547 390),
  (891516, .union 1548 417), (212701, .union 1548 454), (385396, .union 1548 466), (65524, .union 1549 1542), (334277, .union 1550 23),
  (76923, .union 1550 428), (1583824, .union 1553 452), (295209, .union 1554 47), (857553, .union 1554 1549), (526636, .union 1555 45),
  (2705, .union 1555 405), (1381977, .union 1556 39), (174547, .union 1556 390), (926659, .union 1560 457), (55443, .union 1560 465),
  (301456, .union 1560 468), (196519, .union 1560 481), (38224, .union 1560 1541), (65524, .union 1560 1542), (190147, .union 1561 1542),
  (65524, .union 1561 1547), (27300, .union 1561 1556), (677776, .union 1562 424), (245301, .union 1562 432), (340101, .union 1564 45),
  (209004, .union 1564 390), (654982, .union 1569 396), (891516, .union 1569 401), (1583824, .union 1570 480), (76923, .union 1571 391),
  (76923, .union 1571 436), (638184, .union 1571 454), (65524, .union 1572 45), (1041877, .union 1572 61), (45362, .union 1572 480),
  (857553, .union 1573 484), (65524, .union 1573 1571), (63958, .union 1574 420), (180602, .union 1576 450), (744568, .union 1576 451),
  (264919, .union 1576 1543), (76923, .union 1577 395), (399848, .union 1577 1558), (75553, .union 1578 54), (782001, .union 1578 481),
  (65524, .union 1578 1545), (646216, .union 1580 432), (136323, .union 1584 30), (1381977, .union 1584 43), (65524, .union 1584 1561),
  (135017, .union 1586 1564), (65524, .union 1586 1571), (276861, .union 1586 1580), (586226, .union 1588 393), (923077, .union 1592 465),
  (39474, .union 1665 15), (464460, .union 1665 23), (646792, .union 1665 57), (667342, .union 1666 43), (244429, .union 1666 53),
  (238956, .union 1666 1564), (393735, .union 1667 51), (975130, .union 1668 27), (175596, .union 1668 29), (393735, .union 1669 1576),
  (275593, .union 1670 1539), (118142, .union 1670 1550), (742377, .union 1672 1585), (408349, .union 1672 1586), (56885, .union 1673 1548),
  (336851, .union 1673 1588), (393735, .union 1674 1550), (393735, .union 1676 1547), (1150726, .union 1680 15), (393735, .union 1681 1572),
  (393735, .union 1682 1555), (393735, .union 1684 1546), (393735, .union 1688 30), (227649, .union 1696 51), (923077, .union 1696 1557),
  (212888, .union 1697 30), (180847, .union 1697 1561), (393735, .union 1698 1545), (393735, .union 1700 1554), (393735, .union 1704 1561),
  (393735, .union 1712 58), (859119, .union 1793 1574), (450139, .union 1794 61), (408980, .union 1794 1577), (37326, .union 1795 1572),
  (859119, .union 1796 15), (37326, .union 1797 1569), (37326, .union 1798 1558), (373216, .union 1800 29), (485903, .union 1800 1558),
  (37326, .union 1801 57), (37326, .union 1802 1547), (37326, .union 1804 1539), (51923, .union 1808 29), (807196, .union 1808 59),
  (37326, .union 1809 1548), (37326, .union 1810 1545), (37326, .union 1812 1547), (37326, .union 1816 1586), (859119, .union 1824 53),
  (37326, .union 1825 46), (37326, .union 1826 53), (37326, .union 1828 1577), (37326, .union 1832 1554), (37326, .union 1840 53),
  (245321, .union 1920 1543), (180700, .union 1920 1585), (409581, .union 1984 53), (11000000, .known 2047), (8278770, .known 2046),
  (8278770, .known 2045), (8278770, .known 2043), (8278770, .known 2039), (8278770, .known 2031), (8278770, .known 2015),
  (10000000, .known 1983), (1941916, .fixed 131 false), (1941916, .fixed 133 false), (1941916, .fixed 134 false), (1941916, .fixed 137 false),
  (1941916, .fixed 138 false), (1941916, .fixed 140 false), (1941916, .fixed 145 false), (1941916, .fixed 146 false), (1941916, .fixed 148 false),
  (1941916, .fixed 152 false), (1941916, .fixed 161 false), (1941916, .fixed 162 false), (1941916, .fixed 164 false), (1941916, .fixed 168 false),
  (1941916, .fixed 176 false), (1715110, .fixed 259 false), (1715110, .fixed 261 false), (1715110, .fixed 262 false), (1715110, .fixed 265 false),
  (1715110, .fixed 266 false), (1715110, .fixed 268 false), (1715110, .fixed 273 false), (1715110, .fixed 274 false), (1715110, .fixed 276 false),
  (1715110, .fixed 280 false), (1715110, .fixed 289 false), (1715110, .fixed 290 false), (1715110, .fixed 292 false), (1715110, .fixed 296 false),
  (1715110, .fixed 304 false), (2278770, .fixed 7 false), (2278770, .fixed 11 false), (2278770, .fixed 13 false), (2278770, .fixed 14 false),
  (2278770, .fixed 19 false), (2278770, .fixed 21 false), (2278770, .fixed 22 false), (2278770, .fixed 25 false), (2278770, .fixed 26 false),
  (2278770, .fixed 28 false), (2278770, .fixed 35 false), (2278770, .fixed 37 false), (2278770, .fixed 38 false), (2278770, .fixed 41 false),
  (2278770, .fixed 42 false), (2278770, .fixed 44 false), (2278770, .fixed 49 false), (2278770, .fixed 50 false), (2278770, .fixed 52 false),
  (2278770, .fixed 56 false), (1378256, .fixed 385 false), (1378256, .fixed 386 false), (1378256, .fixed 388 false), (1378256, .fixed 392 false),
  (1378256, .fixed 400 false), (1378256, .fixed 416 false), (1916718, .fixed 1537 false), (1916718, .fixed 1538 false), (1916718, .fixed 1540 false),
  (1916718, .fixed 1544 false), (1916718, .fixed 1552 false), (1916718, .fixed 1568 false), (1579864, .fixed 1664 false), (1353058, .fixed 1792 false),
  (1952000, .fixed 448 false), (1616222, .fixed 135 false), (1616222, .fixed 139 false), (1616222, .fixed 141 false), (1616222, .fixed 142 false),
  (1616222, .fixed 147 false), (1616222, .fixed 149 false), (1616222, .fixed 150 false), (1616222, .fixed 153 false), (1616222, .fixed 154 false),
  (1616222, .fixed 156 false), (1616222, .fixed 163 false), (1616222, .fixed 165 false), (1616222, .fixed 166 false), (1616222, .fixed 169 false),
  (1616222, .fixed 170 false), (1616222, .fixed 172 false), (1616222, .fixed 177 false), (1616222, .fixed 178 false), (1616222, .fixed 180 false),
  (1616222, .fixed 184 false), (1324614, .fixed 263 false), (1324614, .fixed 267 false), (1324614, .fixed 269 false), (1324614, .fixed 270 false),
  (1324614, .fixed 275 false), (1324614, .fixed 277 false), (1324614, .fixed 278 false), (1324614, .fixed 281 false), (1324614, .fixed 282 false),
  (1324614, .fixed 284 false), (1324614, .fixed 291 false), (1324614, .fixed 293 false), (1324614, .fixed 294 false), (1324614, .fixed 297 false),
  (1324614, .fixed 298 false), (1324614, .fixed 300 false), (1324614, .fixed 305 false), (1324614, .fixed 306 false), (1324614, .fixed 308 false),
  (1324614, .fixed 312 false), (962674, .fixed 143 false), (962674, .fixed 151 false), (962674, .fixed 155 false), (962674, .fixed 157 false),
  (962674, .fixed 158 false), (962674, .fixed 167 false), (962674, .fixed 171 false), (962674, .fixed 173 false), (962674, .fixed 174 false),
  (962674, .fixed 179 false), (962674, .fixed 181 false), (962674, .fixed 182 false), (962674, .fixed 185 false), (962674, .fixed 186 false),
  (962674, .fixed 188 false), (606265, .fixed 271 false), (606265, .fixed 279 false), (606265, .fixed 283 false), (606265, .fixed 285 false),
  (606265, .fixed 286 false), (606265, .fixed 295 false), (606265, .fixed 299 false), (606265, .fixed 301 false), (606265, .fixed 302 false),
  (606265, .fixed 307 false), (606265, .fixed 309 false), (606265, .fixed 310 false), (606265, .fixed 313 false), (606265, .fixed 314 false),
  (606265, .fixed 316 false)]

def sevenTree6Node8 : ShapeUnsat 11 sevenTree6Shape sevenTree6Fix8 :=
  .leaf sevenTree6Combo8 (lpPass_from_elevenFast sevenTree6Shape (shapeKnown 11 sevenTree6Shape) sevenTree6Fix8
    sevenTree6Combo8 sevenTree6Slots sevenTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree6Node8

end UnionClosedBoundary.FiniteMask
