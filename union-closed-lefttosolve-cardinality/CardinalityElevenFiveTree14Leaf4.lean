import CardinalityElevenFiveTree14Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree14Combo4 : ShapeLPCombo 11 := [
  (10, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (19, .score 5),
  (18, .score 8), (18, .score 9), (12, .score 10), (70, .union 53 7), (1, .union 56 11),
  (82, .union 57 13), (74, .union 263 52), (11, .union 263 57), (51, .union 267 51), (40, .union 267 63),
  (30, .union 269 57), (30, .union 304 7), (54, .union 304 11), (75, .union 305 15), (17, .union 306 269),
  (47, .union 306 270), (95, .union 308 11), (5, .union 308 13), (56, .union 312 13), (53, .union 523 51),
  (20, .union 526 49), (63, .union 526 51), (114, .union 560 15), (75, .union 561 525), (57, .union 564 519),
  (24, .union 564 523), (52, .union 568 11), (16, .union 568 15), (126, .union 769 7), (138, .union 769 14),
  (147, .union 769 35), (147, .union 769 37), (166, .union 769 38), (109, .union 769 39), (147, .union 769 41),
  (166, .union 769 42), (109, .union 769 43), (166, .union 769 44), (109, .union 769 45), (134, .union 769 46),
  (122, .union 769 49), (194, .union 769 50), (144, .union 769 52), (105, .union 769 53), (200, .union 769 54),
  (192, .union 769 55), (217, .union 769 56), (200, .union 769 58), (123, .union 769 59), (200, .union 769 60),
  (204, .union 769 61), (153, .union 769 62), (25, .union 769 271), (9, .union 769 291), (9, .union 769 293),
  (34, .union 769 294), (9, .union 769 297), (34, .union 769 298), (34, .union 769 300), (33, .union 769 527),
  (9, .union 769 547), (9, .union 769 549), (34, .union 769 550), (9, .union 769 553), (34, .union 769 554),
  (34, .union 769 556), (54, .union 769 562), (32, .union 769 568), (42, .union 775 47), (8, .union 775 562),
  (38, .union 776 562), (19, .union 778 564), (11, .union 800 769), (166, .union 1031 769), (166, .union 1035 769),
  (166, .union 1037 769), (191, .union 1038 769), (111, .union 1039 769), (63, .union 1059 769), (63, .union 1061 769),
  (88, .union 1062 769), (63, .union 1065 769), (88, .union 1066 769), (88, .union 1068 769), (182, .union 1072 769),
  (26, .union 1073 11), (24, .union 1073 523), (79, .union 1073 769), (154, .union 1074 769), (154, .union 1076 769),
  (154, .union 1080 769), (56, .union 1281 49), (24, .union 1281 50), (34, .union 1281 769), (60, .union 1282 13),
  (19, .union 1282 526), (9, .union 1282 770), (15, .union 1283 13), (51, .union 1283 57), (11, .union 1284 263),
  (26, .union 1284 304), (60, .union 1284 769), (37, .union 1284 774), (44, .union 1285 312), (12, .union 1285 527),
  (10, .union 1285 769), (68, .union 1286 769), (23, .union 1286 772), (133, .union 1288 769), (6, .union 1289 15),
  (16, .union 1289 263), (44, .union 1289 519), (11, .union 1290 267), (31, .union 1290 304), (5, .union 1290 526),
  (5, .union 1290 769), (39, .union 1290 770), (9, .union 1292 51), (11, .union 1292 269), (20, .union 1292 271),
  (5, .union 1292 769), (12, .union 1292 771), (20, .union 1294 769), (53, .union 1312 769), (54, .union 1328 769),
  (88, .union 1537 14), (26, .union 1537 560), (11, .union 1538 519), (67, .union 1538 769), (18, .union 1538 778),
  (37, .union 1538 780), (66, .union 1539 769), (90, .union 1540 270), (43, .union 1540 770), (2, .union 1541 525),
  (64, .union 1541 769), (10, .union 1542 267), (28, .union 1542 769), (53, .union 1542 776), (9, .union 1544 13),
  (11, .union 1544 523), (68, .union 1544 772), (45, .union 1544 1282), (36, .union 1545 306), (29, .union 1545 526),
  (91, .union 1546 769), (91, .union 1548 769), (20, .union 1550 769), (53, .union 1568 769), (54, .union 1584 269),
  (21, .union 1792 14), (34, .union 1792 1292), (35, .union 1984 525), (12, .union 1984 773), (12, .union 1984 777),
  (1100, .known 2047), (788, .known 2046), (846, .known 2045), (846, .known 2043), (846, .known 2039),
  (1000, .known 2031), (149, .fixed 259 false), (149, .fixed 261 false), (169, .fixed 262 false), (149, .fixed 265 false),
  (169, .fixed 266 false), (169, .fixed 268 false), (149, .fixed 515 false), (149, .fixed 517 false), (169, .fixed 518 false),
  (149, .fixed 521 false), (169, .fixed 522 false), (169, .fixed 524 false), (191, .fixed 1027 false), (191, .fixed 1029 false),
  (211, .fixed 1030 false), (191, .fixed 1033 false), (211, .fixed 1034 false), (211, .fixed 1036 false), (69, .fixed 289 false),
  (89, .fixed 290 false), (89, .fixed 292 false), (89, .fixed 296 false), (69, .fixed 545 false), (89, .fixed 546 false),
  (89, .fixed 548 false), (89, .fixed 552 false), (111, .fixed 1057 false), (131, .fixed 1058 false), (131, .fixed 1060 false),
  (131, .fixed 1064 false), (6956, .fixed 769 true)]

def fiveTree14Node4 : ShapeUnsat 11 fiveTree14Shape fiveTree14Fix4 :=
  .leaf fiveTree14Combo4 (lpPass_from_binaryGeneric fiveTree14Shape (shapeKnown 11 fiveTree14Shape) fiveTree14Fix4
    fiveTree14Combo4 fiveTree14Slots fiveTree14Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree14Node4

end UnionClosedBoundary.FiniteMask
