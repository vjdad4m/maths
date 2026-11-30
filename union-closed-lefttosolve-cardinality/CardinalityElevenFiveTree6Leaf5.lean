import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo5 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (11, .score 2), (11, .score 3), (11, .score 4),
  (11, .score 7), (11, .score 8), (13, .score 9), (11, .score 10), (107, .union 135 29),
  (107, .union 263 153), (44, .union 267 154), (64, .union 267 156), (16, .union 269 23), (64, .union 269 154),
  (27, .union 269 156), (48, .union 270 147), (107, .union 275 149), (75, .union 277 30), (16, .union 278 156),
  (48, .union 281 150), (59, .union 281 270), (107, .union 282 139), (91, .union 525 284), (91, .union 531 278),
  (18, .union 538 150), (91, .union 900 519), (51, .union 904 537), (49, .union 912 540), (16, .union 1031 898),
  (64, .union 1035 533), (4, .union 1035 537), (40, .union 1035 904), (42, .union 1037 540), (22, .union 1037 912),
  (16, .union 1038 897), (36, .union 1043 523), (27, .union 1043 533), (44, .union 1043 1037), (56, .union 1046 538),
  (107, .union 1050 1045), (71, .union 1052 534), (107, .union 1409 1049), (20, .union 1410 534), (51, .union 1410 1046),
  (36, .union 1410 1052), (91, .union 1412 526), (16, .union 1412 538), (36, .union 1416 537), (33, .union 1424 15),
  (75, .union 1424 897), (75, .union 1665 15), (16, .union 1665 284), (91, .union 1666 1031), (71, .union 1668 1416),
  (16, .union 1672 27), (75, .union 1672 898), (71, .union 1680 142), (20, .union 1680 912), (91, .union 1793 23),
  (36, .union 1794 142), (55, .union 1794 523), (71, .union 1796 141), (20, .union 1796 1668), (32, .union 1800 30),
  (59, .union 1800 147), (91, .union 1808 27), (91, .union 1920 1038), (36, .union 2016 141), (41, .union 2016 150),
  (32, .union 2016 277), (1100, .known 2047), (771, .known 2046), (771, .known 2045), (771, .known 2043),
  (771, .known 2039), (771, .known 2031), (171, .fixed 131 false), (171, .fixed 133 false), (171, .fixed 134 false),
  (171, .fixed 137 false), (171, .fixed 138 false), (171, .fixed 140 false), (171, .fixed 145 false), (171, .fixed 146 false),
  (171, .fixed 148 false), (171, .fixed 152 false), (171, .fixed 259 false), (171, .fixed 261 false), (171, .fixed 262 false),
  (171, .fixed 265 false), (171, .fixed 266 false), (171, .fixed 268 false), (171, .fixed 273 false), (171, .fixed 274 false),
  (171, .fixed 276 false), (171, .fixed 280 false), (158, .fixed 515 false), (158, .fixed 517 false), (158, .fixed 518 false),
  (158, .fixed 521 false), (158, .fixed 522 false), (158, .fixed 524 false), (158, .fixed 529 false), (158, .fixed 530 false),
  (158, .fixed 532 false), (158, .fixed 536 false), (171, .fixed 1027 false), (171, .fixed 1029 false), (171, .fixed 1030 false),
  (171, .fixed 1033 false), (171, .fixed 1034 false), (171, .fixed 1036 false), (171, .fixed 1041 false), (171, .fixed 1042 false),
  (171, .fixed 1044 false), (171, .fixed 1048 false), (171, .fixed 385 false), (171, .fixed 386 false), (171, .fixed 388 false),
  (171, .fixed 392 false), (171, .fixed 400 false), (158, .fixed 641 false), (158, .fixed 642 false), (158, .fixed 644 false),
  (158, .fixed 648 false), (158, .fixed 656 false), (158, .fixed 769 false), (158, .fixed 770 false), (158, .fixed 772 false),
  (158, .fixed 776 false), (158, .fixed 784 false), (171, .fixed 1153 false), (171, .fixed 1154 false), (171, .fixed 1156 false),
  (171, .fixed 1160 false), (171, .fixed 1168 false), (171, .fixed 1281 false), (171, .fixed 1282 false), (171, .fixed 1284 false),
  (171, .fixed 1288 false), (171, .fixed 1296 false), (158, .fixed 1537 false), (158, .fixed 1538 false), (158, .fixed 1540 false),
  (158, .fixed 1544 false), (158, .fixed 1552 false), (171, .fixed 7 false), (171, .fixed 11 false), (171, .fixed 13 false),
  (171, .fixed 14 false), (171, .fixed 19 false), (171, .fixed 21 false), (171, .fixed 22 false), (171, .fixed 25 false),
  (171, .fixed 26 false), (171, .fixed 28 false), (158, .fixed 896 false), (171, .fixed 1408 false), (158, .fixed 1664 false),
  (158, .fixed 1792 false), (107, .fixed 387 false), (107, .fixed 389 false), (107, .fixed 390 false), (107, .fixed 393 false),
  (107, .fixed 394 false), (107, .fixed 396 false), (107, .fixed 401 false), (107, .fixed 402 false), (107, .fixed 404 false),
  (107, .fixed 408 false), (91, .fixed 643 false), (91, .fixed 645 false), (91, .fixed 646 false), (91, .fixed 649 false),
  (91, .fixed 650 false), (91, .fixed 652 false), (91, .fixed 657 false), (91, .fixed 658 false), (91, .fixed 660 false),
  (91, .fixed 664 false), (91, .fixed 771 false), (91, .fixed 773 false), (91, .fixed 774 false), (91, .fixed 777 false),
  (91, .fixed 778 false), (91, .fixed 780 false), (91, .fixed 785 false), (91, .fixed 786 false), (91, .fixed 788 false),
  (91, .fixed 792 false), (107, .fixed 1155 false), (107, .fixed 1157 false), (107, .fixed 1158 false), (107, .fixed 1161 false),
  (107, .fixed 1162 false), (107, .fixed 1164 false), (107, .fixed 1169 false), (107, .fixed 1170 false), (107, .fixed 1172 false),
  (107, .fixed 1176 false), (107, .fixed 1283 false), (107, .fixed 1285 false), (107, .fixed 1286 false), (107, .fixed 1289 false),
  (107, .fixed 1290 false), (107, .fixed 1292 false), (107, .fixed 1297 false), (107, .fixed 1298 false), (107, .fixed 1300 false),
  (107, .fixed 1304 false), (91, .fixed 1539 false), (91, .fixed 1541 false), (91, .fixed 1542 false), (91, .fixed 1545 false),
  (91, .fixed 1546 false), (91, .fixed 1548 false), (91, .fixed 1553 false), (91, .fixed 1554 false), (91, .fixed 1556 false),
  (91, .fixed 1560 false)]

def fiveTree6Node5 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix5 :=
  .leaf fiveTree6Combo5 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix5
    fiveTree6Combo5 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node5

end UnionClosedBoundary.FiniteMask
