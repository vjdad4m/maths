import CardinalityElevenSixTree2Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree2Combo7 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (8, .score 3), (8, .score 4),
  (8, .score 5), (16, .score 8), (16, .score 9), (23, .score 10), (1, .union 278 63),
  (15, .union 293 63), (91, .union 525 305), (91, .union 531 312), (91, .union 551 285), (90, .union 553 534),
  (58, .union 555 314), (32, .union 555 542), (29, .union 556 298), (63, .union 562 300), (91, .union 1031 565),
  (62, .union 1035 270), (91, .union 1045 63), (16, .union 1047 314), (7, .union 1050 270), (84, .union 1059 284),
  (7, .union 1059 1050), (76, .union 1061 1050), (28, .union 1062 1049), (16, .union 1063 557), (62, .union 1066 1062),
  (16, .union 1067 557), (21, .union 1074 270), (7, .union 1074 284), (16, .union 1075 542), (28, .union 1076 1035),
  (63, .union 1076 1049), (16, .union 1078 309), (16, .union 1081 314), (16, .union 1082 558), (227, .union 1792 15),
  (227, .union 1792 23), (227, .union 1792 27), (227, .union 1792 29), (227, .union 1792 30), (182, .union 1792 31),
  (227, .union 1792 39), (227, .union 1792 43), (227, .union 1792 45), (227, .union 1792 46), (182, .union 1792 47),
  (227, .union 1792 51), (227, .union 1792 53), (227, .union 1792 54), (182, .union 1792 55), (227, .union 1792 57),
  (227, .union 1792 58), (182, .union 1792 59), (227, .union 1792 60), (182, .union 1792 61), (182, .union 1792 62),
  (152, .union 1792 263), (152, .union 1792 267), (152, .union 1792 269), (61, .union 1792 270), (91, .union 1792 271),
  (152, .union 1792 275), (152, .union 1792 277), (151, .union 1792 278), (91, .union 1792 279), (152, .union 1792 281),
  (152, .union 1792 282), (91, .union 1792 283), (61, .union 1792 284), (91, .union 1792 286), (152, .union 1792 291),
  (137, .union 1792 293), (152, .union 1792 294), (91, .union 1792 295), (152, .union 1792 297), (123, .union 1792 298),
  (91, .union 1792 299), (90, .union 1792 300), (91, .union 1792 301), (91, .union 1792 302), (61, .union 1792 305),
  (152, .union 1792 306), (91, .union 1792 307), (152, .union 1792 308), (75, .union 1792 309), (91, .union 1792 310),
  (61, .union 1792 312), (91, .union 1792 313), (91, .union 1792 316), (152, .union 1792 519), (152, .union 1792 523),
  (61, .union 1792 525), (152, .union 1792 526), (91, .union 1792 527), (61, .union 1792 531), (152, .union 1792 533),
  (62, .union 1792 534), (91, .union 1792 535), (152, .union 1792 537), (152, .union 1792 538), (91, .union 1792 539),
  (152, .union 1792 540), (91, .union 1792 541), (43, .union 1792 542), (152, .union 1792 547), (152, .union 1792 549),
  (152, .union 1792 550), (61, .union 1792 553), (152, .union 1792 554), (123, .union 1792 556), (58, .union 1792 557),
  (75, .union 1792 558), (152, .union 1792 561), (90, .union 1792 562), (91, .union 1792 563), (152, .union 1792 564),
  (91, .union 1792 566), (152, .union 1792 568), (91, .union 1792 569), (91, .union 1792 570), (91, .union 1792 572),
  (77, .union 1792 771), (77, .union 1792 773), (77, .union 1792 774), (77, .union 1792 777), (77, .union 1792 778),
  (77, .union 1792 780), (77, .union 1792 785), (77, .union 1792 786), (77, .union 1792 788), (77, .union 1792 792),
  (77, .union 1792 801), (77, .union 1792 802), (77, .union 1792 804), (77, .union 1792 808), (77, .union 1792 816),
  (91, .union 1792 1037), (91, .union 1792 1038), (16, .union 1792 1039), (91, .union 1792 1043), (91, .union 1792 1046),
  (16, .union 1792 1051), (91, .union 1792 1052), (16, .union 1792 1053), (16, .union 1792 1054), (15, .union 1792 1061),
  (91, .union 1792 1065), (29, .union 1792 1066), (91, .union 1792 1068), (16, .union 1792 1069), (79, .union 1792 1070),
  (91, .union 1792 1073), (62, .union 1792 1074), (16, .union 1792 1077), (91, .union 1792 1080), (16, .union 1792 1084),
  (16, .union 1792 1283), (16, .union 1792 1285), (16, .union 1792 1286), (16, .union 1792 1289), (16, .union 1792 1290),
  (72, .union 1792 1292), (16, .union 1792 1297), (16, .union 1792 1298), (72, .union 1792 1300), (16, .union 1792 1304),
  (16, .union 1792 1313), (16, .union 1792 1314), (16, .union 1792 1316), (16, .union 1792 1320), (16, .union 1792 1328),
  (16, .union 1792 1539), (16, .union 1792 1541), (16, .union 1792 1542), (16, .union 1792 1545), (16, .union 1792 1546),
  (16, .union 1792 1548), (16, .union 1792 1553), (16, .union 1792 1554), (16, .union 1792 1556), (16, .union 1792 1560),
  (16, .union 1792 1569), (16, .union 1792 1570), (16, .union 1792 1572), (16, .union 1792 1576), (16, .union 1792 1584),
  (1, .union 1984 553), (1100, .known 2047), (841, .known 2046), (841, .known 2045), (841, .known 2043),
  (841, .known 2039), (841, .known 2031), (841, .known 2015), (183, .fixed 259 false), (183, .fixed 261 false),
  (183, .fixed 262 false), (183, .fixed 265 false), (183, .fixed 266 false), (183, .fixed 268 false), (183, .fixed 273 false),
  (183, .fixed 274 false), (183, .fixed 276 false), (183, .fixed 280 false), (183, .fixed 289 false), (183, .fixed 290 false),
  (183, .fixed 292 false), (183, .fixed 296 false), (183, .fixed 304 false), (183, .fixed 515 false), (183, .fixed 517 false),
  (183, .fixed 518 false), (183, .fixed 521 false), (183, .fixed 522 false), (183, .fixed 524 false), (183, .fixed 529 false),
  (183, .fixed 530 false), (183, .fixed 532 false), (183, .fixed 536 false), (183, .fixed 545 false), (183, .fixed 546 false),
  (183, .fixed 548 false), (183, .fixed 552 false), (183, .fixed 560 false), (135, .fixed 1027 false), (135, .fixed 1029 false),
  (135, .fixed 1030 false), (135, .fixed 1033 false), (135, .fixed 1034 false), (135, .fixed 1036 false), (135, .fixed 1041 false),
  (135, .fixed 1042 false), (135, .fixed 1044 false), (135, .fixed 1048 false), (135, .fixed 1057 false), (135, .fixed 1058 false),
  (135, .fixed 1060 false), (135, .fixed 1064 false), (135, .fixed 1072 false), (241, .fixed 7 false), (241, .fixed 11 false),
  (241, .fixed 13 false), (241, .fixed 14 false), (241, .fixed 19 false), (241, .fixed 21 false), (241, .fixed 22 false),
  (241, .fixed 25 false), (241, .fixed 26 false), (241, .fixed 28 false), (241, .fixed 35 false), (241, .fixed 37 false),
  (241, .fixed 38 false), (241, .fixed 41 false), (241, .fixed 42 false), (241, .fixed 44 false), (241, .fixed 49 false),
  (241, .fixed 50 false), (241, .fixed 52 false), (241, .fixed 56 false), (124, .fixed 769 false), (124, .fixed 770 false),
  (124, .fixed 772 false), (124, .fixed 776 false), (124, .fixed 784 false), (124, .fixed 800 false), (77, .fixed 1281 false),
  (77, .fixed 1282 false), (77, .fixed 1284 false), (77, .fixed 1288 false), (77, .fixed 1296 false), (77, .fixed 1312 false),
  (77, .fixed 1537 false), (77, .fixed 1538 false), (77, .fixed 1540 false), (77, .fixed 1544 false), (77, .fixed 1552 false),
  (77, .fixed 1568 false), (14676, .fixed 1792 true)]

def sixTree2Node7 : ShapeUnsat 11 sixTree2Shape sixTree2Fix7 :=
  .leaf sixTree2Combo7 (lpPass_from_elevenFast sixTree2Shape (shapeKnown 11 sixTree2Shape) sixTree2Fix7
    sixTree2Combo7 sixTree2Slots sixTree2Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree2Node7

end UnionClosedBoundary.FiniteMask
