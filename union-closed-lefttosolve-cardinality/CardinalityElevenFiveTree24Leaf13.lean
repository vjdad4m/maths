import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo13 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (23, .score 5),
  (9, .score 6), (8, .score 7), (7, .score 8), (25, .score 9), (5, .union 1539 428),
  (6, .union 1539 482), (18, .union 1541 294), (30, .union 1541 428), (6, .union 1541 488), (18, .union 1545 46),
  (17, .union 1545 364), (250, .union 1568 15), (104, .union 1568 39), (104, .union 1568 43), (104, .union 1568 45),
  (91, .union 1568 46), (40, .union 1568 47), (226, .union 1568 71), (226, .union 1568 75), (226, .union 1568 77),
  (231, .union 1568 78), (190, .union 1568 79), (80, .union 1568 99), (80, .union 1568 101), (85, .union 1568 102),
  (11, .union 1568 103), (80, .union 1568 105), (85, .union 1568 106), (85, .union 1568 108), (17, .union 1568 110),
  (240, .union 1568 135), (240, .union 1568 139), (240, .union 1568 141), (245, .union 1568 142), (208, .union 1568 143),
  (94, .union 1568 163), (94, .union 1568 165), (99, .union 1568 166), (29, .union 1568 167), (94, .union 1568 169),
  (99, .union 1568 170), (29, .union 1568 171), (99, .union 1568 172), (29, .union 1568 173), (35, .union 1568 174),
  (217, .union 1568 195), (217, .union 1568 197), (221, .union 1568 198), (179, .union 1568 199), (217, .union 1568 201),
  (221, .union 1568 202), (179, .union 1568 203), (221, .union 1568 204), (179, .union 1568 205), (185, .union 1568 206),
  (70, .union 1568 225), (75, .union 1568 226), (75, .union 1568 228), (6, .union 1568 230), (75, .union 1568 232),
  (250, .union 1568 263), (250, .union 1568 267), (250, .union 1568 269), (255, .union 1568 270), (219, .union 1568 271),
  (104, .union 1568 291), (104, .union 1568 293), (91, .union 1568 294), (40, .union 1568 295), (104, .union 1568 297),
  (108, .union 1568 298), (40, .union 1568 299), (108, .union 1568 300), (40, .union 1568 301), (226, .union 1568 323),
  (226, .union 1568 325), (231, .union 1568 326), (190, .union 1568 327), (226, .union 1568 329), (231, .union 1568 330),
  (190, .union 1568 331), (231, .union 1568 332), (190, .union 1568 333), (196, .union 1568 334), (80, .union 1568 353),
  (85, .union 1568 354), (85, .union 1568 356), (85, .union 1568 360), (11, .union 1568 361), (17, .union 1568 362),
  (240, .union 1568 387), (240, .union 1568 389), (245, .union 1568 390), (208, .union 1568 391), (240, .union 1568 393),
  (245, .union 1568 394), (208, .union 1568 395), (245, .union 1568 396), (208, .union 1568 397), (214, .union 1568 398),
  (94, .union 1568 417), (99, .union 1568 418), (99, .union 1568 420), (29, .union 1568 421), (35, .union 1568 422),
  (99, .union 1568 424), (29, .union 1568 425), (35, .union 1568 426), (217, .union 1568 449), (221, .union 1568 450),
  (179, .union 1568 451), (221, .union 1568 452), (179, .union 1568 453), (185, .union 1568 454), (221, .union 1568 456),
  (179, .union 1568 457), (185, .union 1568 458), (185, .union 1568 460), (75, .union 1568 480), (81, .union 1568 496),
  (152, .union 1568 1542), (94, .union 1568 1543), (152, .union 1568 1546), (94, .union 1568 1547), (94, .union 1568 1549),
  (100, .union 1568 1550), (13, .union 1568 1551), (57, .union 1600 1574), (62, .union 1600 1578), (21, .union 1601 1548),
  (129, .union 1602 1568), (65, .union 1603 1568), (129, .union 1604 1568), (65, .union 1605 1568), (71, .union 1606 1568),
  (129, .union 1608 1568), (65, .union 1609 1568), (71, .union 1610 1568), (71, .union 1612 1568), (17, .union 1664 1574),
  (12, .union 1664 1578), (21, .union 1664 1634), (20, .union 1664 1636), (138, .union 1665 1568), (104, .union 1666 1548),
  (5, .union 1666 1576), (34, .union 1666 1601), (83, .union 1667 1568), (1, .union 1668 1569), (2, .union 1668 1576),
  (34, .union 1668 1601), (21, .union 1668 1640), (83, .union 1669 1568), (89, .union 1670 1568), (109, .union 1672 1539),
  (34, .union 1672 1601), (83, .union 1673 1568), (89, .union 1674 1568), (24, .union 1675 1541), (84, .union 1675 1568),
  (89, .union 1676 1568), (10, .union 1678 109), (35, .union 1678 1541), (65, .union 1678 1568), (33, .union 1697 1541),
  (9, .union 1697 1545), (27, .union 1728 1548), (6, .union 1728 1570), (6, .union 1728 1572), (1, .union 1728 1636),
  (54, .union 1729 1568), (60, .union 1730 1568), (60, .union 1732 1568), (163, .union 1736 1568), (98, .union 1792 1568),
  (79, .union 1792 1728), (120, .union 1793 1568), (28, .union 1793 1668), (152, .union 1794 1568), (94, .union 1795 1568),
  (152, .union 1796 1568), (94, .union 1797 1568), (100, .union 1798 1568), (13, .union 1799 1568), (152, .union 1800 1568),
  (94, .union 1801 1568), (1, .union 1802 1541), (99, .union 1802 1568), (13, .union 1803 1568), (100, .union 1804 1568),
  (13, .union 1805 1568), (20, .union 1806 1568), (11, .union 1824 107), (46, .union 1824 302), (11, .union 1824 355),
  (6, .union 1824 357), (29, .union 1824 419), (1, .union 1825 109), (34, .union 1825 1664), (17, .union 1826 1664),
  (57, .union 1826 1668), (6, .union 1828 236), (17, .union 1828 358), (34, .union 1828 1545), (17, .union 1828 1664),
  (6, .union 1832 234), (1, .union 1832 358), (28, .union 1832 1539), (22, .union 1832 1600), (17, .union 1832 1664),
  (17, .union 1834 1664), (18, .union 1836 1600), (129, .union 1856 1568), (65, .union 1857 1568), (71, .union 1858 1568),
  (71, .union 1860 1568), (71, .union 1864 1568), (5, .union 1888 357), (16, .union 1888 1545), (53, .union 1920 1545),
  (90, .union 1920 1568), (83, .union 1921 1568), (89, .union 1922 1568), (89, .union 1924 1568), (84, .union 1925 1568),
  (7, .union 1926 1568), (89, .union 1928 1568), (84, .union 1929 1568), (7, .union 1930 1568), (7, .union 1932 1568),
  (138, .union 1984 1568), (1100, .known 2047), (846, .known 2046), (857, .known 2045), (857, .known 2043),
  (857, .known 2039), (1000, .known 2031), (139, .fixed 35 false), (139, .fixed 37 false), (143, .fixed 38 false),
  (139, .fixed 41 false), (143, .fixed 42 false), (143, .fixed 44 false), (235, .fixed 67 false), (235, .fixed 69 false),
  (238, .fixed 70 false), (235, .fixed 73 false), (238, .fixed 74 false), (238, .fixed 76 false), (246, .fixed 131 false),
  (246, .fixed 133 false), (250, .fixed 134 false), (246, .fixed 137 false), (250, .fixed 138 false), (250, .fixed 140 false),
  (253, .fixed 259 false), (253, .fixed 261 false), (257, .fixed 262 false), (253, .fixed 265 false), (257, .fixed 266 false),
  (257, .fixed 268 false), (121, .fixed 97 false), (125, .fixed 98 false), (125, .fixed 100 false), (125, .fixed 104 false),
  (132, .fixed 161 false), (136, .fixed 162 false), (136, .fixed 164 false), (136, .fixed 168 false), (227, .fixed 193 false),
  (231, .fixed 194 false), (231, .fixed 196 false), (231, .fixed 200 false), (139, .fixed 289 false), (143, .fixed 290 false),
  (143, .fixed 292 false), (143, .fixed 296 false), (235, .fixed 321 false), (238, .fixed 322 false), (238, .fixed 324 false),
  (238, .fixed 328 false), (246, .fixed 385 false), (250, .fixed 386 false), (250, .fixed 388 false), (250, .fixed 392 false),
  (253, .fixed 7 false), (253, .fixed 11 false), (253, .fixed 13 false), (257, .fixed 14 false), (174, .fixed 1537 false),
  (177, .fixed 1538 false), (177, .fixed 1540 false), (177, .fixed 1544 false), (117, .fixed 224 false), (125, .fixed 352 false),
  (136, .fixed 416 false), (231, .fixed 448 false), (20982, .fixed 1568 true)]

def fiveTree24Node13 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix13 :=
  .leaf fiveTree24Combo13 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix13
    fiveTree24Combo13 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node13

end UnionClosedBoundary.FiniteMask
