import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo8 : ShapeLPCombo 11 := [
  (82, .score 0), (82, .score 1), (82, .score 2), (82, .score 3), (82, .score 4),
  (126, .score 6), (122, .score 7), (126, .score 8), (215, .score 9), (65, .union 151 93),
  (561, .union 199 27), (495, .union 206 143), (561, .union 211 29), (495, .union 213 87), (66, .union 213 155),
  (66, .union 217 23), (495, .union 217 27), (504, .union 218 23), (57, .union 218 151), (226, .union 220 94),
  (77, .union 271 151), (549, .union 283 91), (107, .union 283 151), (77, .union 285 151), (516, .union 327 29),
  (347, .union 334 31), (362, .union 348 31), (89, .union 391 91), (495, .union 406 23), (492, .union 409 331),
  (269, .union 449 286), (335, .union 452 220), (77, .union 452 451), (118, .union 456 93), (774, .union 456 94),
  (77, .union 457 454), (77, .union 460 348), (77, .union 465 458), (77, .union 468 348), (77, .union 472 159),
  (561, .union 480 214), (516, .union 480 342), (57, .union 484 79), (775, .union 1539 31), (155, .union 1539 79),
  (656, .union 1539 496), (788, .union 1541 79), (184, .union 1541 155), (527, .union 1541 157), (816, .union 1542 93),
  (519, .union 1542 157), (561, .union 1545 203), (561, .union 1545 395), (278, .union 1545 397), (185, .union 1545 488),
  (472, .union 1546 391), (283, .union 1546 397), (362, .union 1547 398), (561, .union 1547 403), (561, .union 1548 405),
  (66, .union 1548 406), (380, .union 1548 410), (579, .union 1548 449), (923, .union 1549 285), (77, .union 1550 279),
  (662, .union 1553 151), (312, .union 1553 155), (612, .union 1553 1550), (67, .union 1554 23), (362, .union 1554 91),
  (516, .union 1554 346), (181, .union 1555 283), (181, .union 1555 410), (561, .union 1555 412), (692, .union 1556 450),
  (893, .union 1556 464), (555, .union 1557 480), (368, .union 1557 481), (923, .union 1558 271), (67, .union 1560 29),
  (505, .union 1560 87), (731, .union 1560 286), (923, .union 1561 279), (496, .union 1562 482), (103, .union 1562 488),
  (324, .union 1562 496), (923, .union 1564 484), (157, .union 1601 30), (516, .union 1601 333), (516, .union 1601 339),
  (463, .union 1602 30), (305, .union 1602 205), (24, .union 1602 287), (439, .union 1603 341), (362, .union 1604 30),
  (77, .union 1604 341), (180, .union 1605 15), (77, .union 1608 466), (923, .union 1608 1543), (144, .union 1610 345),
  (70, .union 1616 29), (122, .union 1616 30), (29, .union 1616 143), (439, .union 1617 29), (189, .union 1618 345),
  (250, .union 1618 1542), (256, .union 1620 205), (183, .union 1620 345), (200, .union 1665 450), (856, .union 1666 30),
  (1226, .union 1668 15), (238, .union 1669 15), (246, .union 1669 481), (189, .union 1670 1608), (295, .union 1670 1610),
  (705, .union 1672 27), (521, .union 1672 143), (45, .union 1673 449), (484, .union 1674 1616), (484, .union 1676 482),
  (1045, .union 1680 158), (484, .union 1681 155), (400, .union 1682 15), (84, .union 1682 30), (484, .union 1684 23),
  (484, .union 1688 1667), (391, .union 1728 29), (69, .union 1793 409), (480, .union 1793 452), (640, .union 1793 1554),
  (87, .union 1794 1541), (77, .union 1794 1612), (1025, .union 1794 1665), (439, .union 1795 1616), (7, .union 1796 27),
  (45, .union 1796 1604), (259, .union 1796 1605), (439, .union 1796 1606), (439, .union 1796 1624), (42, .union 1797 398),
  (397, .union 1797 1602), (24, .union 1798 95), (235, .union 1798 1550), (181, .union 1798 1680), (169, .union 1800 334),
  (692, .union 1800 488), (328, .union 1800 1666), (157, .union 1801 398), (282, .union 1801 1560), (66, .union 1802 206),
  (24, .union 1804 331), (42, .union 1804 1666), (373, .union 1804 1802), (705, .union 1808 1604), (439, .union 1808 1609),
  (45, .union 1808 1616), (77, .union 1809 453), (362, .union 1809 1612), (439, .union 1810 1673), (439, .union 1812 1728),
  (276, .union 1816 27), (163, .union 1816 283), (427, .union 1856 23), (366, .union 1856 481), (830, .union 1920 1546),
  (11000, .known 2047), (8276, .known 2046), (8276, .known 2045), (8276, .known 2043), (8276, .known 2039),
  (8276, .known 2031), (10000, .known 2015), (1968, .fixed 67 false), (1968, .fixed 69 false), (1968, .fixed 70 false),
  (1968, .fixed 73 false), (1968, .fixed 74 false), (1968, .fixed 76 false), (1968, .fixed 81 false), (1968, .fixed 82 false),
  (1968, .fixed 84 false), (1968, .fixed 88 false), (1996, .fixed 131 false), (1996, .fixed 133 false), (1996, .fixed 134 false),
  (1996, .fixed 137 false), (1996, .fixed 138 false), (1996, .fixed 140 false), (1996, .fixed 145 false), (1996, .fixed 146 false),
  (1996, .fixed 148 false), (1996, .fixed 152 false), (1968, .fixed 259 false), (1968, .fixed 261 false), (1968, .fixed 262 false),
  (1968, .fixed 265 false), (1968, .fixed 266 false), (1968, .fixed 268 false), (1968, .fixed 273 false), (1968, .fixed 274 false),
  (1968, .fixed 276 false), (1968, .fixed 280 false), (1688, .fixed 193 false), (1688, .fixed 194 false), (1688, .fixed 196 false),
  (1688, .fixed 200 false), (1688, .fixed 208 false), (1660, .fixed 321 false), (1660, .fixed 322 false), (1660, .fixed 324 false),
  (1660, .fixed 328 false), (1660, .fixed 336 false), (1688, .fixed 385 false), (1688, .fixed 386 false), (1688, .fixed 388 false),
  (1688, .fixed 392 false), (1688, .fixed 400 false), (2276, .fixed 7 false), (2276, .fixed 11 false), (2276, .fixed 13 false),
  (2276, .fixed 14 false), (2276, .fixed 19 false), (2276, .fixed 21 false), (2276, .fixed 22 false), (2276, .fixed 25 false),
  (2276, .fixed 26 false), (2276, .fixed 28 false), (1919, .fixed 1537 false), (1919, .fixed 1538 false), (1919, .fixed 1540 false),
  (1919, .fixed 1544 false), (1919, .fixed 1552 false), (1611, .fixed 1600 false), (1639, .fixed 1664 false), (1611, .fixed 1792 false),
  (1380, .fixed 448 false), (1648, .fixed 71 false), (1648, .fixed 75 false), (1648, .fixed 77 false), (1648, .fixed 78 false),
  (1648, .fixed 83 false), (1648, .fixed 85 false), (1648, .fixed 86 false), (1648, .fixed 89 false), (1648, .fixed 90 false),
  (1648, .fixed 92 false), (1685, .fixed 135 false), (1685, .fixed 139 false), (1685, .fixed 141 false), (1685, .fixed 142 false),
  (1685, .fixed 147 false), (1685, .fixed 149 false), (1685, .fixed 150 false), (1685, .fixed 153 false), (1685, .fixed 154 false),
  (1685, .fixed 156 false), (1648, .fixed 263 false), (1648, .fixed 267 false), (1648, .fixed 269 false), (1648, .fixed 270 false),
  (1648, .fixed 275 false), (1648, .fixed 277 false), (1648, .fixed 278 false), (1648, .fixed 281 false), (1648, .fixed 282 false),
  (1648, .fixed 284 false), (1289, .fixed 195 false), (1289, .fixed 197 false), (1289, .fixed 198 false), (1289, .fixed 201 false),
  (1289, .fixed 202 false), (1289, .fixed 204 false), (1289, .fixed 209 false), (1289, .fixed 210 false), (1289, .fixed 212 false),
  (1289, .fixed 216 false), (1252, .fixed 323 false), (1252, .fixed 325 false), (1252, .fixed 326 false), (1252, .fixed 329 false),
  (1252, .fixed 330 false), (1252, .fixed 332 false), (1252, .fixed 337 false), (1252, .fixed 338 false), (1252, .fixed 340 false),
  (1252, .fixed 344 false), (1289, .fixed 387 false), (1289, .fixed 389 false), (1289, .fixed 390 false), (1289, .fixed 393 false),
  (1289, .fixed 394 false), (1289, .fixed 396 false), (1289, .fixed 401 false), (1289, .fixed 402 false), (1289, .fixed 404 false),
  (1289, .fixed 408 false)]

def sixTree12Node8 : ShapeUnsat 11 sixTree12Shape sixTree12Fix8 :=
  .leaf sixTree12Combo8 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix8
    sixTree12Combo8 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node8

end UnionClosedBoundary.FiniteMask
