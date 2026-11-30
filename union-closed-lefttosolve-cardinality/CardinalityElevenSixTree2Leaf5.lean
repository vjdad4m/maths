import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo5 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 5), (12, .score 8), (12, .score 9), (12, .score 10), (118, .union 51 45),
  (91, .union 773 54), (17, .union 777 55), (17, .union 788 780), (20, .union 801 54), (17, .union 801 59),
  (55, .union 801 778), (27, .union 816 53), (8, .union 816 54), (68, .union 1283 43), (23, .union 1283 46),
  (91, .union 1285 46), (91, .union 1289 57), (5, .union 1290 46), (27, .union 1290 57), (15, .union 1290 58),
  (70, .union 1292 58), (91, .union 1297 1286), (91, .union 1313 804), (2, .union 1314 60), (91, .union 1316 808),
  (91, .union 1320 60), (26, .union 1328 60), (64, .union 1328 777), (2, .union 1328 778), (91, .union 1541 1300),
  (17, .union 1542 31), (74, .union 1542 1304), (35, .union 1545 778), (56, .union 1545 816), (91, .union 1548 53),
  (91, .union 1553 774), (77, .union 1554 802), (14, .union 1554 1539), (74, .union 1556 780), (17, .union 1556 792),
  (11, .union 1560 777), (74, .union 1560 788), (6, .union 1560 1292), (91, .union 1569 785), (32, .union 1570 27),
  (59, .union 1570 792), (91, .union 1572 786), (86, .union 1576 27), (82, .union 1584 1546), (77, .union 1793 23),
  (29, .union 1794 15), (48, .union 1794 29), (8, .union 1796 29), (29, .union 1796 30), (17, .union 1796 47),
  (15, .union 1796 792), (9, .union 1796 1546), (77, .union 1800 1539), (50, .union 1808 43), (27, .union 1808 771),
  (29, .union 1824 39), (17, .union 1824 61), (17, .union 1824 62), (15, .union 1824 1292), (33, .union 1984 58),
  (64, .union 1984 771), (14, .union 1984 802), (64, .union 1984 1298), (17, .union 1984 1304), (9, .union 1984 1584),
  (41, .union 1985 23), (44, .union 1985 1290), (5, .union 1985 1576), (89, .union 1986 15), (62, .union 1988 29),
  (27, .union 1988 1298), (89, .union 1992 30), (89, .union 2000 1314), (89, .union 2016 39), (1100, .known 2047),
  (777, .known 2046), (777, .known 2045), (777, .known 2043), (777, .known 2039), (777, .known 2031),
  (777, .known 2015), (167, .fixed 259 false), (167, .fixed 261 false), (167, .fixed 262 false), (167, .fixed 265 false),
  (167, .fixed 266 false), (167, .fixed 268 false), (167, .fixed 273 false), (167, .fixed 274 false), (167, .fixed 276 false),
  (167, .fixed 280 false), (167, .fixed 289 false), (167, .fixed 290 false), (167, .fixed 292 false), (167, .fixed 296 false),
  (167, .fixed 304 false), (167, .fixed 515 false), (167, .fixed 517 false), (167, .fixed 518 false), (167, .fixed 521 false),
  (167, .fixed 522 false), (167, .fixed 524 false), (167, .fixed 529 false), (167, .fixed 530 false), (167, .fixed 532 false),
  (167, .fixed 536 false), (167, .fixed 545 false), (167, .fixed 546 false), (167, .fixed 548 false), (167, .fixed 552 false),
  (167, .fixed 560 false), (167, .fixed 1027 false), (167, .fixed 1029 false), (167, .fixed 1030 false), (167, .fixed 1033 false),
  (167, .fixed 1034 false), (167, .fixed 1036 false), (167, .fixed 1041 false), (167, .fixed 1042 false), (167, .fixed 1044 false),
  (167, .fixed 1048 false), (167, .fixed 1057 false), (167, .fixed 1058 false), (167, .fixed 1060 false), (167, .fixed 1064 false),
  (167, .fixed 1072 false), (177, .fixed 7 false), (177, .fixed 11 false), (177, .fixed 13 false), (177, .fixed 14 false),
  (177, .fixed 19 false), (177, .fixed 21 false), (177, .fixed 22 false), (177, .fixed 25 false), (177, .fixed 26 false),
  (177, .fixed 28 false), (177, .fixed 35 false), (177, .fixed 37 false), (177, .fixed 38 false), (177, .fixed 41 false),
  (177, .fixed 42 false), (177, .fixed 44 false), (177, .fixed 49 false), (177, .fixed 50 false), (177, .fixed 52 false),
  (177, .fixed 56 false), (156, .fixed 769 false), (156, .fixed 770 false), (156, .fixed 772 false), (156, .fixed 776 false),
  (156, .fixed 784 false), (156, .fixed 800 false), (156, .fixed 1281 false), (156, .fixed 1282 false), (156, .fixed 1284 false),
  (156, .fixed 1288 false), (156, .fixed 1296 false), (156, .fixed 1312 false), (156, .fixed 1537 false), (156, .fixed 1538 false),
  (156, .fixed 1540 false), (156, .fixed 1544 false), (156, .fixed 1552 false), (156, .fixed 1568 false), (145, .fixed 1792 false),
  (105, .fixed 263 false), (105, .fixed 267 false), (105, .fixed 269 false), (105, .fixed 270 false), (105, .fixed 275 false),
  (105, .fixed 277 false), (105, .fixed 278 false), (105, .fixed 281 false), (105, .fixed 282 false), (105, .fixed 284 false),
  (105, .fixed 291 false), (105, .fixed 293 false), (105, .fixed 294 false), (105, .fixed 297 false), (105, .fixed 298 false),
  (105, .fixed 300 false), (105, .fixed 305 false), (105, .fixed 306 false), (105, .fixed 308 false), (105, .fixed 312 false),
  (105, .fixed 519 false), (105, .fixed 523 false), (105, .fixed 525 false), (105, .fixed 526 false), (105, .fixed 531 false),
  (105, .fixed 533 false), (105, .fixed 534 false), (105, .fixed 537 false), (105, .fixed 538 false), (105, .fixed 540 false),
  (105, .fixed 547 false), (105, .fixed 549 false), (105, .fixed 550 false), (105, .fixed 553 false), (105, .fixed 554 false),
  (105, .fixed 556 false), (105, .fixed 561 false), (105, .fixed 562 false), (105, .fixed 564 false), (105, .fixed 568 false),
  (105, .fixed 1031 false), (105, .fixed 1035 false), (105, .fixed 1037 false), (105, .fixed 1038 false), (105, .fixed 1043 false),
  (105, .fixed 1045 false), (105, .fixed 1046 false), (105, .fixed 1049 false), (105, .fixed 1050 false), (105, .fixed 1052 false),
  (105, .fixed 1059 false), (105, .fixed 1061 false), (105, .fixed 1062 false), (105, .fixed 1065 false), (105, .fixed 1066 false),
  (105, .fixed 1068 false), (105, .fixed 1073 false), (105, .fixed 1074 false), (105, .fixed 1076 false), (105, .fixed 1080 false)]

def sixTree2Node5 : ShapeUnsat 11 sixTree2Shape sixTree2Fix5 :=
  .leaf sixTree2Combo5 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix5
    sixTree2Combo5 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node5

end UnionClosedBoundary.FiniteMask
