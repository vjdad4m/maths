import CardinalityElevenFiveTree24Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree24Combo9 : ShapeLPCombo 11 := [
  (84, .score 0), (84, .score 1), (84, .score 2), (84, .score 3), (96, .score 5),
  (96, .score 6), (96, .score 7), (96, .score 8), (282, .score 9), (638, .union 71 39),
  (923, .union 135 39), (314, .union 139 39), (814, .union 139 43), (171, .union 139 45), (141, .union 139 75),
  (182, .union 142 78), (1256, .union 228 143), (1510, .union 263 225), (2, .union 263 232), (1038, .union 267 226),
  (1510, .union 269 232), (626, .union 270 226), (152, .union 353 228), (516, .union 353 270), (819, .union 356 267),
  (845, .union 356 353), (1664, .union 360 354), (423, .union 417 270), (152, .union 418 207), (272, .union 418 269),
  (1241, .union 418 417), (520, .union 420 47), (152, .union 420 232), (121, .union 424 47), (152, .union 450 228),
  (92, .union 450 269), (152, .union 450 303), (152, .union 450 353), (152, .union 450 424), (690, .union 452 15),
  (554, .union 456 15), (37, .union 456 43), (922, .union 456 449), (615, .union 480 47), (385, .union 480 79),
  (435, .union 481 139), (1, .union 481 271), (152, .union 481 456), (872, .union 482 79), (448, .union 484 43),
  (16, .union 484 267), (309, .union 488 270), (563, .union 488 271), (16, .union 496 45), (1779, .union 496 46),
  (184, .union 498 43), (252, .union 498 420), (252, .union 498 424), (1, .union 498 449), (251, .union 498 481),
  (636, .union 500 175), (152, .union 500 335), (152, .union 500 399), (393, .union 504 15), (152, .union 504 111),
  (361, .union 504 263), (34, .union 504 481), (840, .union 1539 45), (96, .union 1539 46), (15, .union 1539 450),
  (392, .union 1541 43), (559, .union 1541 480), (951, .union 1542 450), (128, .union 1543 452), (154, .union 1545 225),
  (105, .union 1545 228), (692, .union 1545 271), (951, .union 1546 77), (951, .union 1548 135), (846, .union 1569 78),
  (846, .union 1570 78), (664, .union 1572 71), (182, .union 1572 141), (846, .union 1601 142), (846, .union 1602 142),
  (846, .union 1604 1576), (741, .union 1632 75), (846, .union 1665 75), (846, .union 1666 141), (846, .union 1668 1608),
  (846, .union 1672 452), (741, .union 1696 449), (205, .union 1728 77), (408, .union 1728 484), (128, .union 1728 1550),
  (846, .union 1793 45), (718, .union 1794 77), (128, .union 1794 1549), (572, .union 1796 71), (146, .union 1796 75),
  (128, .union 1796 1547), (846, .union 1800 141), (741, .union 1824 424), (741, .union 1856 420), (343, .union 1920 15),
  (399, .union 1920 424), (11000, .known 2047), (8238, .known 2046), (8238, .known 2045), (8238, .known 2043),
  (8238, .known 2039), (10000, .known 2031), (2156, .fixed 35 false), (2156, .fixed 37 false), (2156, .fixed 38 false),
  (2156, .fixed 41 false), (2156, .fixed 42 false), (2156, .fixed 44 false), (2156, .fixed 67 false), (2156, .fixed 69 false),
  (2156, .fixed 70 false), (2156, .fixed 73 false), (2156, .fixed 74 false), (2156, .fixed 76 false), (2156, .fixed 131 false),
  (2156, .fixed 133 false), (2156, .fixed 134 false), (2156, .fixed 137 false), (2156, .fixed 138 false), (2156, .fixed 140 false),
  (2156, .fixed 259 false), (2156, .fixed 261 false), (2156, .fixed 262 false), (2156, .fixed 265 false), (2156, .fixed 266 false),
  (2156, .fixed 268 false), (2075, .fixed 97 false), (2075, .fixed 98 false), (2075, .fixed 100 false), (2075, .fixed 104 false),
  (2075, .fixed 161 false), (2075, .fixed 162 false), (2075, .fixed 164 false), (2075, .fixed 168 false), (2075, .fixed 193 false),
  (2075, .fixed 194 false), (2075, .fixed 196 false), (2075, .fixed 200 false), (2075, .fixed 289 false), (2075, .fixed 290 false),
  (2075, .fixed 292 false), (2075, .fixed 296 false), (2075, .fixed 321 false), (2075, .fixed 322 false), (2075, .fixed 324 false),
  (2075, .fixed 328 false), (2075, .fixed 385 false), (2075, .fixed 386 false), (2075, .fixed 388 false), (2075, .fixed 392 false),
  (2238, .fixed 7 false), (2238, .fixed 11 false), (2238, .fixed 13 false), (2238, .fixed 14 false), (1438, .fixed 1537 false),
  (1438, .fixed 1538 false), (1438, .fixed 1540 false), (1438, .fixed 1544 false), (1993, .fixed 224 false), (1993, .fixed 352 false),
  (1993, .fixed 416 false), (1993, .fixed 448 false), (1357, .fixed 1568 false), (1357, .fixed 1600 false), (1357, .fixed 1664 false),
  (1357, .fixed 1792 false), (1769, .fixed 99 false), (1769, .fixed 101 false), (1769, .fixed 102 false), (1769, .fixed 105 false),
  (1769, .fixed 106 false), (1769, .fixed 108 false), (1769, .fixed 163 false), (1769, .fixed 165 false), (1769, .fixed 166 false),
  (1769, .fixed 169 false), (1769, .fixed 170 false), (1769, .fixed 172 false), (1769, .fixed 195 false), (1769, .fixed 197 false),
  (1769, .fixed 198 false), (1769, .fixed 201 false), (1769, .fixed 202 false), (1769, .fixed 204 false), (1769, .fixed 291 false),
  (1769, .fixed 293 false), (1769, .fixed 294 false), (1769, .fixed 297 false), (1769, .fixed 298 false), (1769, .fixed 300 false),
  (1769, .fixed 323 false), (1769, .fixed 325 false), (1769, .fixed 326 false), (1769, .fixed 329 false), (1769, .fixed 330 false),
  (1769, .fixed 332 false), (1769, .fixed 387 false), (1769, .fixed 389 false), (1769, .fixed 390 false), (1769, .fixed 393 false),
  (1769, .fixed 394 false), (1769, .fixed 396 false), (1766, .fixed 103 false), (1128, .fixed 107 false), (1128, .fixed 109 false),
  (1128, .fixed 110 false), (2051, .fixed 167 false), (1942, .fixed 171 false), (1128, .fixed 173 false), (1128, .fixed 174 false),
  (1128, .fixed 199 false), (1269, .fixed 203 false), (1128, .fixed 205 false), (1310, .fixed 206 false), (1128, .fixed 295 false),
  (1128, .fixed 299 false), (1128, .fixed 301 false), (1128, .fixed 302 false), (1128, .fixed 327 false), (1128, .fixed 331 false),
  (1128, .fixed 333 false), (1128, .fixed 334 false), (1128, .fixed 391 false), (1128, .fixed 395 false), (1128, .fixed 397 false),
  (1128, .fixed 398 false), (1000, .fixed 227 false), (1000, .fixed 229 false), (1000, .fixed 230 false), (1000, .fixed 233 false),
  (1000, .fixed 234 false), (1000, .fixed 236 false), (1000, .fixed 355 false), (1845, .fixed 357 false), (1000, .fixed 358 false),
  (1000, .fixed 361 false), (2664, .fixed 362 false), (1000, .fixed 364 false), (2241, .fixed 419 false), (1000, .fixed 421 false),
  (1000, .fixed 422 false), (1000, .fixed 425 false), (1000, .fixed 426 false), (1000, .fixed 428 false), (1000, .fixed 451 false),
  (1000, .fixed 453 false), (1000, .fixed 454 false), (1922, .fixed 457 false), (1000, .fixed 458 false), (1000, .fixed 460 false)]

def fiveTree24Node9 : ShapeUnsat 11 fiveTree24Shape fiveTree24Fix9 :=
  .leaf fiveTree24Combo9 (lpPass_from_binaryGeneric fiveTree24Shape (shapeKnown 11 fiveTree24Shape) fiveTree24Fix9
    fiveTree24Combo9 fiveTree24Slots fiveTree24Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree24Node9

end UnionClosedBoundary.FiniteMask
