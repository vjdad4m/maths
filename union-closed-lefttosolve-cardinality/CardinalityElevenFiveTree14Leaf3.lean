import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree14Combo3 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (10, .score 2), (10, .score 3), (23, .score 5),
  (12, .score 8), (12, .score 9), (12, .score 10), (91, .union 44 35), (12, .union 263 52),
  (103, .union 263 57), (48, .union 267 50), (47, .union 269 56), (27, .union 270 51), (140, .union 304 14),
  (14, .union 304 38), (73, .union 305 270), (103, .union 523 54), (44, .union 560 7), (42, .union 560 14),
  (14, .union 560 37), (14, .union 560 41), (9, .union 561 46), (53, .union 561 526), (3, .union 568 527),
  (23, .union 771 568), (65, .union 773 568), (21, .union 777 52), (17, .union 777 519), (73, .union 780 11),
  (17, .union 780 58), (16, .union 800 50), (29, .union 800 52), (29, .union 800 56), (55, .union 816 267),
  (25, .union 816 519), (12, .union 1031 58), (103, .union 1031 60), (40, .union 1035 774), (62, .union 1037 774),
  (52, .union 1037 778), (65, .union 1038 777), (140, .union 1072 13), (14, .union 1072 38), (91, .union 1073 15),
  (14, .union 1074 270), (91, .union 1080 525), (62, .union 1283 38), (40, .union 1283 312), (103, .union 1285 52),
  (8, .union 1286 53), (6, .union 1286 269), (88, .union 1286 562), (77, .union 1289 7), (18, .union 1289 560),
  (61, .union 1290 7), (18, .union 1290 305), (23, .union 1290 525), (9, .union 1292 43), (91, .union 1292 306),
  (3, .union 1292 562), (73, .union 1312 519), (18, .union 1328 15), (61, .union 1328 526), (42, .union 1539 13),
  (9, .union 1539 45), (3, .union 1539 780), (49, .union 1539 1038), (12, .union 1541 267), (91, .union 1541 308),
  (61, .union 1542 269), (42, .union 1542 771), (91, .union 1545 564), (12, .union 1546 527), (91, .union 1546 1076),
  (95, .union 1548 53), (8, .union 1548 1289), (73, .union 1568 42), (9, .union 1584 39), (13, .union 1584 778),
  (57, .union 1584 1035), (18, .union 1792 42), (136, .union 1792 49), (27, .union 1793 49), (64, .union 1793 50),
  (51, .union 1794 312), (12, .union 1794 523), (29, .union 1794 561), (17, .union 1796 15), (74, .union 1796 58),
  (14, .union 1800 1039), (77, .union 1800 1074), (75, .union 1984 51), (14, .union 1984 271), (38, .union 1984 771),
  (38, .union 1984 773), (38, .union 1984 778), (12, .union 1984 1545), (36, .union 1985 50), (73, .union 1985 56),
  (77, .union 1986 41), (16, .union 1986 56), (17, .union 1986 1035), (109, .union 1988 11), (77, .union 1992 37),
  (22, .union 1992 560), (10, .union 1992 780), (1100, .known 2047), (782, .known 2046), (782, .known 2045),
  (782, .known 2043), (782, .known 2039), (1000, .known 2031), (173, .fixed 259 false), (173, .fixed 261 false),
  (173, .fixed 262 false), (173, .fixed 265 false), (173, .fixed 266 false), (173, .fixed 268 false), (173, .fixed 515 false),
  (173, .fixed 517 false), (173, .fixed 518 false), (173, .fixed 521 false), (173, .fixed 522 false), (173, .fixed 524 false),
  (173, .fixed 1027 false), (173, .fixed 1029 false), (173, .fixed 1030 false), (173, .fixed 1033 false), (173, .fixed 1034 false),
  (173, .fixed 1036 false), (82, .fixed 289 false), (82, .fixed 290 false), (82, .fixed 292 false), (82, .fixed 296 false),
  (82, .fixed 545 false), (82, .fixed 546 false), (82, .fixed 548 false), (82, .fixed 552 false), (82, .fixed 1057 false),
  (82, .fixed 1058 false), (82, .fixed 1060 false), (82, .fixed 1064 false), (164, .fixed 769 false), (164, .fixed 770 false),
  (164, .fixed 772 false), (164, .fixed 776 false), (164, .fixed 1281 false), (164, .fixed 1282 false), (164, .fixed 1284 false),
  (164, .fixed 1288 false), (164, .fixed 1537 false), (164, .fixed 1538 false), (164, .fixed 1540 false), (164, .fixed 1544 false)]

def fiveTree14Node3 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix3 :=
  .leaf fiveTree14Combo3 (lpPass_from_binaryGeneric fiveTree14Shape (shapeKnown 11 fiveTree14Shape) fiveTree14Fix3
    fiveTree14Combo3 fiveTree14Slots fiveTree14Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree14Node3

end UnionClosedBoundary.FiniteMask
