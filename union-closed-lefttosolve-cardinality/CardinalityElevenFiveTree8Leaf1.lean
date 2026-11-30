import CardinalityElevenFiveTree8Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree8Combo1 : ShapeLPCombo 11 := [
  (10, .score 0), (8, .score 1), (10, .score 2), (11, .score 3), (10, .score 4),
  (17, .score 8), (17, .score 9), (17, .score 10), (4, .union 263 22), (20, .union 263 26),
  (55, .union 263 27), (1, .union 269 28), (6, .union 270 11), (13, .union 270 30), (1, .union 277 26),
  (77, .union 282 23), (11, .union 282 27), (34, .union 284 25), (2, .union 519 23), (22, .union 519 267),
  (71, .union 519 281), (13, .union 523 15), (76, .union 523 277), (19, .union 525 29), (11, .union 525 278),
  (4, .union 526 270), (50, .union 531 29), (41, .union 531 270), (72, .union 533 267), (81, .union 534 11),
  (8, .union 534 21), (22, .union 537 21), (29, .union 537 30), (18, .union 538 19), (19, .union 540 30),
  (21, .union 540 263), (94, .union 769 13), (83, .union 770 14), (25, .union 770 31), (35, .union 771 15),
  (26, .union 772 21), (67, .union 772 22), (15, .union 773 13), (2, .union 773 31), (34, .union 774 25),
  (40, .union 776 22), (49, .union 776 26), (10, .union 777 23), (17, .union 778 15), (11, .union 778 23),
  (9, .union 780 27), (90, .union 784 7), (12, .union 785 30), (30, .union 786 15), (11, .union 788 15),
  (5, .union 792 15), (13, .union 1031 15), (36, .union 1031 284), (46, .union 1031 538), (5, .union 1035 19),
  (84, .union 1035 278), (25, .union 1037 25), (14, .union 1037 30), (31, .union 1037 275), (9, .union 1038 19),
  (19, .union 1038 30), (35, .union 1038 31), (24, .union 1038 540), (31, .union 1043 14), (20, .union 1043 15),
  (40, .union 1043 525), (10, .union 1045 23), (62, .union 1045 526), (74, .union 1046 269), (15, .union 1046 537),
  (15, .union 1049 29), (29, .union 1049 270), (22, .union 1049 526), (12, .union 1050 11), (51, .union 1050 13),
  (20, .union 1050 538), (65, .union 1052 275), (94, .union 1281 21), (16, .union 1282 22), (92, .union 1282 26),
  (35, .union 1283 26), (78, .union 1284 7), (15, .union 1284 11), (16, .union 1285 29), (34, .union 1286 27),
  (88, .union 1288 28), (10, .union 1289 30), (28, .union 1290 23), (9, .union 1292 23), (7, .union 1296 7),
  (56, .union 1296 22), (27, .union 1296 28), (12, .union 1297 21), (30, .union 1298 29), (11, .union 1300 15),
  (5, .union 1304 22), (90, .union 1537 25), (14, .union 1538 14), (89, .union 1538 19), (30, .union 1539 7),
  (29, .union 1540 14), (60, .union 1540 28), (11, .union 1541 27), (29, .union 1542 27), (26, .union 1544 13),
  (58, .union 1544 19), (5, .union 1545 30), (23, .union 1546 30), (4, .union 1548 30), (86, .union 1552 11),
  (7, .union 1553 23), (25, .union 1554 21), (6, .union 1556 28), (43, .union 1792 14), (22, .union 2016 19),
  (14, .union 2016 22), (1100, .known 2047), (793, .known 2046), (834, .known 2045), (790, .known 2043),
  (776, .known 2039), (780, .known 2031), (159, .fixed 259 false), (144, .fixed 261 false), (158, .fixed 262 false),
  (140, .fixed 265 false), (153, .fixed 266 false), (139, .fixed 268 false), (141, .fixed 273 false), (155, .fixed 274 false),
  (140, .fixed 276 false), (135, .fixed 280 false), (155, .fixed 515 false), (140, .fixed 517 false), (154, .fixed 518 false),
  (136, .fixed 521 false), (149, .fixed 522 false), (135, .fixed 524 false), (137, .fixed 529 false), (151, .fixed 530 false),
  (136, .fixed 532 false), (132, .fixed 536 false), (155, .fixed 1027 false), (140, .fixed 1029 false), (154, .fixed 1030 false),
  (136, .fixed 1033 false), (149, .fixed 1034 false), (135, .fixed 1036 false), (137, .fixed 1041 false), (151, .fixed 1042 false),
  (136, .fixed 1044 false), (132, .fixed 1048 false)]

def fiveTree8Node1 : ShapeUnsat 11 fiveTree8Shape fiveTree8Fix1 :=
  .leaf fiveTree8Combo1 (lpPass_from_binaryGeneric fiveTree8Shape (shapeKnown 11 fiveTree8Shape) fiveTree8Fix1
    fiveTree8Combo1 fiveTree8Slots fiveTree8Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree8Node1

end UnionClosedBoundary.FiniteMask
