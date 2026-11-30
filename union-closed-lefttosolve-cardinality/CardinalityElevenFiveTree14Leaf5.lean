import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree14Combo5 : ShapeLPCombo 11 := [
  (9, .score 0), (6, .score 1), (6, .score 2), (6, .score 3), (34, .score 5),
  (23, .score 8), (9, .score 9), (8, .score 10), (57, .union 44 15), (28, .union 267 62),
  (102, .union 269 49), (6, .union 269 55), (83, .union 270 38), (251, .union 289 7), (251, .union 289 11),
  (251, .union 289 13), (239, .union 289 14), (92, .union 289 15), (62, .union 289 37), (62, .union 289 41),
  (123, .union 289 50), (66, .union 289 51), (123, .union 289 52), (66, .union 289 53), (92, .union 289 54),
  (123, .union 289 56), (66, .union 289 57), (92, .union 289 58), (92, .union 289 60), (49, .union 289 270),
  (83, .union 296 289), (13, .union 523 35), (83, .union 523 42), (6, .union 523 59), (6, .union 523 61),
  (11, .union 523 62), (14, .union 525 45), (49, .union 526 35), (26, .union 526 44), (41, .union 527 46),
  (37, .union 545 525), (22, .union 546 15), (37, .union 546 526), (58, .union 548 527), (6, .union 552 13),
  (27, .union 552 15), (9, .union 556 289), (15, .union 560 523), (83, .union 560 526), (34, .union 561 527),
  (61, .union 562 525), (32, .union 564 523), (29, .union 564 527), (61, .union 568 15), (57, .union 769 263),
  (52, .union 769 527), (55, .union 770 519), (8, .union 772 7), (14, .union 772 43), (32, .union 772 263),
  (77, .union 772 519), (76, .union 773 770), (103, .union 774 519), (427, .union 775 289), (9, .union 776 15),
  (14, .union 778 39), (19, .union 779 289), (25, .union 780 552), (19, .union 781 289), (52, .union 782 289),
  (250, .union 1031 289), (250, .union 1035 289), (250, .union 1037 289), (277, .union 1038 289), (40, .union 1039 271),
  (76, .union 1039 771), (15, .union 1039 776), (76, .union 1039 777), (26, .union 1039 778), (29, .union 1057 525),
  (20, .union 1057 526), (8, .union 1058 11), (1, .union 1058 13), (39, .union 1058 289), (23, .union 1058 523),
  (31, .union 1060 267), (39, .union 1060 289), (42, .union 1064 289), (28, .union 1064 525), (110, .union 1072 289),
  (48, .union 1073 289), (75, .union 1074 289), (75, .union 1076 289), (75, .union 1080 289), (63, .union 1281 778),
  (59, .union 1281 780), (143, .union 1282 289), (91, .union 1283 289), (143, .union 1284 289), (91, .union 1285 289),
  (118, .union 1286 289), (37, .union 1287 289), (3, .union 1288 270), (140, .union 1288 289), (91, .union 1289 289),
  (118, .union 1290 289), (37, .union 1291 289), (118, .union 1292 289), (37, .union 1293 289), (73, .union 1294 289),
  (134, .union 1537 289), (47, .union 1537 523), (40, .union 1537 525), (242, .union 1538 289), (9, .union 1539 267),
  (210, .union 1539 289), (40, .union 1540 14), (201, .union 1540 289), (218, .union 1541 289), (245, .union 1542 289),
  (193, .union 1543 289), (233, .union 1544 289), (9, .union 1544 780), (218, .union 1545 289), (245, .union 1546 289),
  (240, .union 1547 289), (245, .union 1548 289), (232, .union 1549 289), (266, .union 1550 289), (9, .union 1551 550),
  (9, .union 1551 554), (24, .union 1551 1062), (24, .union 1551 1066), (24, .union 1551 1068), (26, .union 1568 267),
  (18, .union 1568 271), (43, .union 1584 289), (118, .union 1792 289), (59, .union 1793 289), (14, .union 1794 267),
  (72, .union 1794 776), (19, .union 1796 263), (32, .union 1796 289), (35, .union 1796 776), (31, .union 1798 289),
  (27, .union 1800 525), (47, .union 1800 526), (2, .union 1800 769), (10, .union 1800 780), (103, .union 1802 289),
  (85, .union 1804 289), (157, .union 1984 289), (63, .union 1985 289), (102, .union 1986 289), (102, .union 1988 289),
  (102, .union 1992 289), (1100, .known 2047), (817, .known 2046), (880, .known 2045), (880, .known 2043),
  (880, .known 2039), (1000, .known 2031), (135, .fixed 259 false), (135, .fixed 261 false), (156, .fixed 262 false),
  (135, .fixed 265 false), (156, .fixed 266 false), (156, .fixed 268 false), (234, .fixed 515 false), (234, .fixed 517 false),
  (255, .fixed 518 false), (234, .fixed 521 false), (255, .fixed 522 false), (255, .fixed 524 false), (246, .fixed 1027 false),
  (246, .fixed 1029 false), (267, .fixed 1030 false), (246, .fixed 1033 false), (267, .fixed 1034 false), (267, .fixed 1036 false),
  (9661, .fixed 289 true)]

def fiveTree14Node5 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix5 :=
  .leaf fiveTree14Combo5 (lpPass_from_binaryGeneric fiveTree14Shape (shapeKnown 11 fiveTree14Shape) fiveTree14Fix5
    fiveTree14Combo5 fiveTree14Slots fiveTree14Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree14Node5

end UnionClosedBoundary.FiniteMask
