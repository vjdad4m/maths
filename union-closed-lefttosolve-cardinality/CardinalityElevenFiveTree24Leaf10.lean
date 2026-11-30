import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo10 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (5, .score 2), (5, .score 3), (14, .score 5),
  (14, .score 6), (14, .score 7), (6, .score 8), (22, .score 9), (64, .union 78 47),
  (29, .union 135 43), (29, .union 135 71), (17, .union 139 45), (21, .union 139 77), (18, .union 141 46),
  (16, .union 142 78), (43, .union 143 71), (54, .union 227 15), (141, .union 227 39), (62, .union 227 77),
  (41, .union 227 135), (103, .union 227 139), (176, .union 227 142), (78, .union 232 227), (31, .union 236 45),
  (164, .union 263 227), (76, .union 267 227), (28, .union 269 225), (69, .union 269 227), (234, .union 270 227),
  (33, .union 270 228), (128, .union 271 227), (45, .union 303 141), (80, .union 353 227), (17, .union 354 226),
  (53, .union 356 263), (35, .union 356 267), (45, .union 356 335), (62, .union 357 227), (23, .union 358 75),
  (45, .union 360 228), (62, .union 362 15), (64, .union 417 143), (8, .union 418 227), (73, .union 418 267),
  (76, .union 420 227), (62, .union 420 361), (27, .union 421 399), (22, .union 422 269), (40, .union 422 417),
  (154, .union 424 227), (62, .union 425 227), (10, .union 426 227), (6, .union 426 269), (103, .union 449 227),
  (56, .union 450 271), (48, .union 450 428), (92, .union 452 45), (1, .union 452 143), (62, .union 454 453),
  (121, .union 456 46), (33, .union 456 267), (21, .union 457 356), (16, .union 458 420), (45, .union 458 426),
  (108, .union 460 15), (15, .union 460 421), (23, .union 484 418), (23, .union 488 354), (77, .union 496 227),
  (18, .union 500 399), (18, .union 504 227), (116, .union 1539 227), (112, .union 1541 43), (54, .union 1541 227),
  (166, .union 1542 227), (64, .union 1543 354), (13, .union 1543 364), (166, .union 1545 227), (11, .union 1546 77),
  (155, .union 1546 227), (77, .union 1547 227), (217, .union 1548 227), (138, .union 1549 227), (138, .union 1550 227),
  (18, .union 1551 364), (26, .union 1569 75), (38, .union 1569 227), (85, .union 1570 227), (94, .union 1572 78),
  (41, .union 1572 457), (38, .union 1573 227), (11, .union 1574 75), (135, .union 1576 227), (38, .union 1577 358),
  (11, .union 1578 227), (27, .union 1578 1574), (100, .union 1580 227), (39, .union 1601 227), (85, .union 1602 79),
  (135, .union 1604 227), (3, .union 1605 78), (36, .union 1605 227), (18, .union 1606 227), (20, .union 1606 1569),
  (21, .union 1608 71), (114, .union 1608 141), (15, .union 1609 78), (23, .union 1609 79), (38, .union 1610 71),
  (100, .union 1612 227), (53, .union 1632 227), (44, .union 1665 47), (11, .union 1665 71), (85, .union 1666 227),
  (135, .union 1668 227), (38, .union 1669 227), (16, .union 1670 271), (23, .union 1670 452), (72, .union 1672 360),
  (63, .union 1672 364), (38, .union 1673 227), (38, .union 1674 227), (100, .union 1676 227), (53, .union 1696 46),
  (53, .union 1728 227), (160, .union 1793 227), (98, .union 1794 77), (52, .union 1794 227), (10, .union 1794 421),
  (69, .union 1795 227), (210, .union 1796 227), (131, .union 1797 227), (131, .union 1798 227), (9, .union 1799 421),
  (210, .union 1800 227), (131, .union 1801 227), (131, .union 1802 227), (9, .union 1803 1601), (81, .union 1804 75),
  (39, .union 1804 428), (72, .union 1804 480), (52, .union 1805 45), (30, .union 1805 1665), (11, .union 1806 226),
  (71, .union 1806 269), (43, .union 1824 135), (15, .union 1824 141), (71, .union 1824 269), (31, .union 1825 227),
  (31, .union 1826 227), (92, .union 1828 227), (92, .union 1832 227), (36, .union 1836 360), (129, .union 1856 227),
  (31, .union 1857 452), (31, .union 1858 227), (92, .union 1860 227), (92, .union 1864 227), (36, .union 1868 1601),
  (129, .union 1920 227), (24, .union 1921 353), (7, .union 1921 452), (2, .union 1922 227), (29, .union 1922 364),
  (92, .union 1924 227), (92, .union 1928 227), (36, .union 1932 428), (1100, .known 2047), (780, .known 2046),
  (780, .known 2045), (897, .known 2043), (897, .known 2039), (1000, .known 2031), (155, .fixed 35 false),
  (194, .fixed 37 false), (194, .fixed 38 false), (194, .fixed 41 false), (194, .fixed 42 false), (234, .fixed 44 false),
  (155, .fixed 67 false), (194, .fixed 69 false), (194, .fixed 70 false), (194, .fixed 73 false), (194, .fixed 74 false),
  (234, .fixed 76 false), (155, .fixed 131 false), (194, .fixed 133 false), (194, .fixed 134 false), (194, .fixed 137 false),
  (194, .fixed 138 false), (234, .fixed 140 false), (214, .fixed 259 false), (253, .fixed 261 false), (253, .fixed 262 false),
  (253, .fixed 265 false), (253, .fixed 266 false), (292, .fixed 268 false), (131, .fixed 97 false), (131, .fixed 98 false),
  (170, .fixed 100 false), (170, .fixed 104 false), (131, .fixed 161 false), (131, .fixed 162 false), (170, .fixed 164 false),
  (170, .fixed 168 false), (131, .fixed 193 false), (131, .fixed 194 false), (170, .fixed 196 false), (170, .fixed 200 false),
  (190, .fixed 289 false), (190, .fixed 290 false), (229, .fixed 292 false), (229, .fixed 296 false), (190, .fixed 321 false),
  (190, .fixed 322 false), (229, .fixed 324 false), (229, .fixed 328 false), (190, .fixed 385 false), (190, .fixed 386 false),
  (229, .fixed 388 false), (229, .fixed 392 false), (219, .fixed 7 false), (219, .fixed 11 false), (258, .fixed 13 false),
  (258, .fixed 14 false), (175, .fixed 1537 false), (175, .fixed 1538 false), (214, .fixed 1540 false), (214, .fixed 1544 false),
  (106, .fixed 224 false), (165, .fixed 352 false), (165, .fixed 416 false), (165, .fixed 448 false), (150, .fixed 1568 false),
  (150, .fixed 1600 false), (150, .fixed 1664 false), (209, .fixed 1792 false), (59, .fixed 99 false), (110, .fixed 101 false),
  (110, .fixed 102 false), (110, .fixed 105 false), (110, .fixed 106 false), (160, .fixed 108 false), (59, .fixed 163 false),
  (110, .fixed 165 false), (110, .fixed 166 false), (110, .fixed 169 false), (110, .fixed 170 false), (160, .fixed 172 false),
  (59, .fixed 195 false), (110, .fixed 197 false), (110, .fixed 198 false), (110, .fixed 201 false), (110, .fixed 202 false),
  (160, .fixed 204 false), (135, .fixed 291 false), (185, .fixed 293 false), (185, .fixed 294 false), (185, .fixed 297 false),
  (185, .fixed 298 false), (236, .fixed 300 false), (135, .fixed 323 false), (185, .fixed 325 false), (185, .fixed 326 false),
  (185, .fixed 329 false), (185, .fixed 330 false), (236, .fixed 332 false), (135, .fixed 387 false), (185, .fixed 389 false),
  (185, .fixed 390 false), (185, .fixed 393 false), (185, .fixed 394 false), (236, .fixed 396 false), (8, .fixed 103 false),
  (8, .fixed 107 false), (69, .fixed 109 false), (69, .fixed 110 false), (8, .fixed 167 false), (8, .fixed 171 false),
  (69, .fixed 173 false), (69, .fixed 174 false), (36, .fixed 199 false), (8, .fixed 203 false), (69, .fixed 205 false),
  (85, .fixed 206 false), (100, .fixed 295 false), (100, .fixed 299 false), (162, .fixed 301 false), (162, .fixed 302 false),
  (100, .fixed 327 false), (100, .fixed 331 false), (162, .fixed 333 false), (162, .fixed 334 false), (100, .fixed 391 false),
  (100, .fixed 395 false), (162, .fixed 397 false), (162, .fixed 398 false), (6705, .fixed 227 true)]

def fiveTree24Node10 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix10 :=
  .leaf fiveTree24Combo10 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix10
    fiveTree24Combo10 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node10

end UnionClosedBoundary.FiniteMask
