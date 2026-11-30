import CardinalityElevenSixTree12Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree12Combo13 : ShapeLPCombo 11 := [
  (17, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (9, .score 6), (9, .score 7), (9, .score 8), (27, .score 9), (81, .union 1537 15),
  (142, .union 1537 23), (134, .union 1537 27), (70, .union 1537 29), (169, .union 1537 30), (109, .union 1537 31),
  (137, .union 1537 71), (137, .union 1537 75), (136, .union 1537 77), (225, .union 1537 78), (79, .union 1537 79),
  (141, .union 1537 83), (126, .union 1537 85), (229, .union 1537 86), (84, .union 1537 87), (229, .union 1537 90),
  (84, .union 1537 91), (229, .union 1537 92), (84, .union 1537 93), (191, .union 1537 94), (136, .union 1537 135),
  (137, .union 1537 139), (136, .union 1537 141), (225, .union 1537 142), (79, .union 1537 143), (229, .union 1537 150),
  (84, .union 1537 151), (141, .union 1537 153), (229, .union 1537 154), (84, .union 1537 155), (229, .union 1537 156),
  (84, .union 1537 157), (191, .union 1537 158), (116, .union 1537 195), (116, .union 1537 197), (204, .union 1537 198),
  (53, .union 1537 199), (116, .union 1537 201), (204, .union 1537 202), (53, .union 1537 203), (204, .union 1537 204),
  (53, .union 1537 205), (161, .union 1537 206), (120, .union 1537 209), (208, .union 1537 210), (58, .union 1537 211),
  (208, .union 1537 212), (58, .union 1537 213), (166, .union 1537 214), (208, .union 1537 216), (58, .union 1537 217),
  (166, .union 1537 218), (166, .union 1537 220), (137, .union 1537 267), (137, .union 1537 269), (225, .union 1537 270),
  (79, .union 1537 271), (126, .union 1537 277), (229, .union 1537 278), (84, .union 1537 279), (141, .union 1537 281),
  (229, .union 1537 282), (84, .union 1537 283), (229, .union 1537 284), (84, .union 1537 285), (191, .union 1537 286),
  (116, .union 1537 323), (116, .union 1537 325), (204, .union 1537 326), (53, .union 1537 327), (116, .union 1537 329),
  (204, .union 1537 330), (53, .union 1537 331), (204, .union 1537 332), (53, .union 1537 333), (161, .union 1537 334),
  (120, .union 1537 337), (208, .union 1537 338), (58, .union 1537 339), (208, .union 1537 340), (58, .union 1537 341),
  (166, .union 1537 342), (208, .union 1537 344), (58, .union 1537 345), (166, .union 1537 346), (166, .union 1537 348),
  (116, .union 1537 387), (116, .union 1537 389), (204, .union 1537 390), (53, .union 1537 391), (116, .union 1537 393),
  (204, .union 1537 394), (53, .union 1537 395), (204, .union 1537 396), (161, .union 1537 398), (120, .union 1537 401),
  (208, .union 1537 402), (126, .union 1537 403), (208, .union 1537 404), (58, .union 1537 405), (166, .union 1537 406),
  (208, .union 1537 408), (166, .union 1537 410), (166, .union 1537 412), (144, .union 1537 448), (95, .union 1537 449),
  (183, .union 1537 450), (183, .union 1537 452), (135, .union 1537 454), (183, .union 1537 456), (135, .union 1537 458),
  (135, .union 1537 460), (187, .union 1537 464), (140, .union 1537 466), (140, .union 1537 468), (140, .union 1537 472),
  (247, .union 1537 480), (37, .union 1537 481), (213, .union 1537 482), (213, .union 1537 484), (150, .union 1537 486),
  (213, .union 1537 488), (150, .union 1537 490), (150, .union 1537 492), (218, .union 1537 496), (156, .union 1537 498),
  (156, .union 1537 500), (156, .union 1537 504), (82, .union 1538 147), (22, .union 1538 481), (59, .union 1540 448),
  (9, .union 1540 481), (78, .union 1542 89), (80, .union 1544 1537), (40, .union 1544 1539), (40, .union 1544 1541),
  (63, .union 1545 89), (46, .union 1545 397), (5, .union 1546 263), (16, .union 1546 277), (128, .union 1548 275),
  (68, .union 1550 1537), (15, .union 1552 30), (111, .union 1552 149), (37, .union 1552 481), (1, .union 1554 77),
  (1, .union 1554 141), (43, .union 1554 147), (15, .union 1556 149), (7, .union 1556 397), (132, .union 1560 263),
  (73, .union 1562 1537), (73, .union 1564 1537), (16, .union 1600 15), (35, .union 1600 30), (16, .union 1600 147),
  (16, .union 1600 149), (18, .union 1602 29), (64, .union 1604 1563), (41, .union 1606 1537), (20, .union 1608 23),
  (41, .union 1610 1537), (42, .union 1612 1537), (46, .union 1616 15), (31, .union 1618 1537), (16, .union 1618 1540),
  (47, .union 1620 1537), (47, .union 1624 1537), (15, .union 1664 15), (31, .union 1664 30), (16, .union 1664 85),
  (13, .union 1664 275), (1, .union 1664 1606), (1, .union 1664 1610), (19, .union 1665 1604), (74, .union 1666 29),
  (33, .union 1666 1608), (28, .union 1668 27), (19, .union 1668 1601), (54, .union 1668 1608), (5, .union 1668 1616),
  (42, .union 1670 1537), (47, .union 1672 1602), (60, .union 1672 1616), (41, .union 1674 1537), (1, .union 1674 1600),
  (42, .union 1676 1537), (45, .union 1680 1542), (42, .union 1680 1602), (24, .union 1680 1604), (47, .union 1682 1537),
  (47, .union 1684 1537), (31, .union 1688 1537), (16, .union 1688 1538), (86, .union 1728 1537), (16, .union 1730 1537),
  (16, .union 1732 1537), (16, .union 1736 1537), (21, .union 1744 1537), (144, .union 1792 1537), (57, .union 1793 409),
  (40, .union 1793 1538), (66, .union 1793 1540), (44, .union 1794 1553), (63, .union 1794 1664), (62, .union 1796 1546),
  (45, .union 1796 1554), (42, .union 1798 1537), (34, .union 1800 1556), (73, .union 1800 1558), (42, .union 1802 1537),
  (1, .union 1803 409), (42, .union 1804 1554), (10, .union 1806 1537), (45, .union 1808 1546), (61, .union 1808 1600),
  (4, .union 1808 1664), (47, .union 1810 1537), (47, .union 1812 1537), (31, .union 1816 1537), (11, .union 1816 1540),
  (5, .union 1816 1542), (10, .union 1856 1545), (76, .union 1856 1556), (16, .union 1858 1537), (16, .union 1860 1537),
  (82, .union 1864 1537), (97, .union 1868 1537), (83, .union 1872 1537), (86, .union 1920 1537), (79, .union 1922 1537),
  (92, .union 1924 1537), (92, .union 1928 1537), (26, .union 1936 1537), (1100, .known 2047), (647, .known 2046),
  (852, .known 2045), (852, .known 2043), (852, .known 2039), (861, .known 2031), (1000, .known 2015),
  (167, .fixed 67 false), (167, .fixed 69 false), (235, .fixed 70 false), (167, .fixed 73 false), (235, .fixed 74 false),
  (235, .fixed 76 false), (170, .fixed 81 false), (239, .fixed 82 false), (239, .fixed 84 false), (239, .fixed 88 false),
  (167, .fixed 131 false), (167, .fixed 133 false), (235, .fixed 134 false), (167, .fixed 137 false), (235, .fixed 138 false),
  (235, .fixed 140 false), (170, .fixed 145 false), (239, .fixed 146 false), (239, .fixed 148 false), (239, .fixed 152 false),
  (167, .fixed 259 false), (167, .fixed 261 false), (235, .fixed 262 false), (167, .fixed 265 false), (235, .fixed 266 false),
  (235, .fixed 268 false), (170, .fixed 273 false), (239, .fixed 274 false), (239, .fixed 276 false), (239, .fixed 280 false),
  (151, .fixed 193 false), (219, .fixed 194 false), (219, .fixed 196 false), (219, .fixed 200 false), (222, .fixed 208 false),
  (151, .fixed 321 false), (219, .fixed 322 false), (219, .fixed 324 false), (219, .fixed 328 false), (222, .fixed 336 false),
  (151, .fixed 385 false), (219, .fixed 386 false), (219, .fixed 388 false), (219, .fixed 392 false), (222, .fixed 400 false),
  (183, .fixed 7 false), (183, .fixed 11 false), (183, .fixed 13 false), (252, .fixed 14 false), (186, .fixed 19 false),
  (186, .fixed 21 false), (255, .fixed 22 false), (186, .fixed 25 false), (255, .fixed 26 false), (255, .fixed 28 false),
  (20561, .fixed 1537 true)]

def sixTree12Node13 : ShapeUnsat 11 sixTree12Shape sixTree12Fix13 :=
  .leaf sixTree12Combo13 (lpPass_from_elevenFast sixTree12Shape (shapeKnown 11 sixTree12Shape) sixTree12Fix13
    sixTree12Combo13 sixTree12Slots sixTree12Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree12Node13

end UnionClosedBoundary.FiniteMask
