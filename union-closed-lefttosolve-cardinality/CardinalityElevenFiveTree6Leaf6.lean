import CardinalityElevenFiveTree6Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree6Combo6 : ShapeLPCombo 11 := [
  (11, .score 0), (11, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (14, .score 7), (13, .score 8), (11, .score 9), (11, .score 10), (28, .union 135 31),
  (31, .union 139 30), (6, .union 142 15), (3, .union 142 27), (75, .union 147 30), (14, .union 153 147),
  (40, .union 156 30), (58, .union 263 139), (30, .union 263 142), (35, .union 269 142), (85, .union 270 156),
  (11, .union 275 141), (3, .union 275 263), (65, .union 275 269), (69, .union 277 267), (45, .union 278 141),
  (17, .union 278 157), (107, .union 281 150), (28, .union 282 154), (79, .union 284 154), (8, .union 387 155),
  (56, .union 387 158), (19, .union 387 285), (19, .union 387 286), (112, .union 519 387), (104, .union 523 149),
  (21, .union 525 135), (109, .union 525 387), (130, .union 526 387), (14, .union 527 387), (40, .union 531 135),
  (47, .union 531 387), (130, .union 533 387), (130, .union 534 387), (23, .union 535 387), (130, .union 537 387),
  (130, .union 538 387), (23, .union 539 387), (148, .union 540 387), (45, .union 541 387), (45, .union 542 387),
  (25, .union 643 531), (81, .union 645 282), (10, .union 645 401), (7, .union 646 396), (91, .union 649 387),
  (91, .union 650 387), (72, .union 652 27), (29, .union 652 387), (8, .union 652 390), (9, .union 657 269),
  (82, .union 657 646), (24, .union 658 270), (48, .union 658 278), (53, .union 771 27), (22, .union 771 267),
  (29, .union 773 387), (64, .union 773 408), (8, .union 774 523), (93, .union 777 153), (31, .union 778 15),
  (111, .union 780 387), (62, .union 785 778), (93, .union 786 387), (111, .union 788 387), (111, .union 792 387),
  (15, .union 897 387), (39, .union 897 396), (54, .union 898 387), (72, .union 900 387), (31, .union 904 387),
  (41, .union 904 393), (72, .union 912 387), (3, .union 1031 646), (109, .union 1031 664), (112, .union 1035 387),
  (130, .union 1037 387), (130, .union 1038 387), (23, .union 1039 401), (112, .union 1043 387), (43, .union 1045 387),
  (29, .union 1045 393), (58, .union 1045 394), (130, .union 1046 387), (130, .union 1049 387), (130, .union 1050 387),
  (23, .union 1051 387), (148, .union 1052 387), (45, .union 1053 387), (45, .union 1054 387), (42, .union 1155 29),
  (31, .union 1155 785), (3, .union 1157 149), (69, .union 1157 387), (91, .union 1158 15), (23, .union 1161 1047),
  (48, .union 1162 284), (42, .union 1162 396), (109, .union 1164 387), (91, .union 1169 387), (5, .union 1170 394),
  (85, .union 1170 774), (109, .union 1172 387), (64, .union 1176 660), (3, .union 1176 1161), (69, .union 1283 29),
  (6, .union 1283 660), (93, .union 1285 387), (23, .union 1286 387), (70, .union 1286 402), (9, .union 1289 29),
  (14, .union 1289 31), (29, .union 1289 387), (42, .union 1289 1176), (62, .union 1290 390), (24, .union 1290 408),
  (16, .union 1292 142), (25, .union 1292 387), (70, .union 1292 389), (26, .union 1297 29), (48, .union 1297 643),
  (19, .union 1297 658), (3, .union 1298 387), (111, .union 1300 387), (111, .union 1304 387), (15, .union 1409 387),
  (39, .union 1409 660), (54, .union 1410 387), (28, .union 1412 387), (7, .union 1412 394), (38, .union 1412 401),
  (72, .union 1416 387), (7, .union 1424 387), (66, .union 1424 1161), (88, .union 1539 404), (8, .union 1539 1290),
  (114, .union 1541 387), (114, .union 1542 387), (3, .union 1543 387), (114, .union 1545 387), (114, .union 1546 387),
  (3, .union 1547 387), (132, .union 1548 387), (25, .union 1550 23), (8, .union 1553 527), (19, .union 1553 1157),
  (86, .union 1553 1298), (114, .union 1554 387), (3, .union 1555 387), (132, .union 1556 387), (25, .union 1557 23),
  (25, .union 1558 23), (132, .union 1560 387), (25, .union 1561 23), (23, .union 1562 23), (47, .union 1564 23),
  (17, .union 1665 142), (12, .union 1665 275), (40, .union 1665 277), (2, .union 1665 281), (4, .union 1665 1298),
  (75, .union 1666 387), (93, .union 1668 387), (93, .union 1672 387), (93, .union 1680 387), (77, .union 1793 387),
  (77, .union 1794 387), (95, .union 1796 387), (95, .union 1800 387), (3, .union 1804 1562), (95, .union 1808 387),
  (3, .union 1812 387), (3, .union 1816 387), (51, .union 1920 141), (6, .union 1920 387), (60, .union 2016 387),
  (1100, .known 2047), (762, .known 2046), (762, .known 2045), (804, .known 2043), (804, .known 2039),
  (804, .known 2031), (145, .fixed 131 false), (160, .fixed 133 false), (160, .fixed 134 false), (160, .fixed 137 false),
  (160, .fixed 138 false), (174, .fixed 140 false), (160, .fixed 145 false), (160, .fixed 146 false), (174, .fixed 148 false),
  (174, .fixed 152 false), (147, .fixed 259 false), (161, .fixed 261 false), (161, .fixed 262 false), (161, .fixed 265 false),
  (161, .fixed 266 false), (175, .fixed 268 false), (161, .fixed 273 false), (161, .fixed 274 false), (175, .fixed 276 false),
  (175, .fixed 280 false), (163, .fixed 515 false), (177, .fixed 517 false), (177, .fixed 518 false), (177, .fixed 521 false),
  (177, .fixed 522 false), (191, .fixed 524 false), (177, .fixed 529 false), (177, .fixed 530 false), (191, .fixed 532 false),
  (191, .fixed 536 false), (163, .fixed 1027 false), (177, .fixed 1029 false), (177, .fixed 1030 false), (177, .fixed 1033 false),
  (177, .fixed 1034 false), (191, .fixed 1036 false), (177, .fixed 1041 false), (177, .fixed 1042 false), (191, .fixed 1044 false),
  (191, .fixed 1048 false), (131, .fixed 385 false), (131, .fixed 386 false), (145, .fixed 388 false), (145, .fixed 392 false),
  (145, .fixed 400 false), (147, .fixed 641 false), (147, .fixed 642 false), (161, .fixed 644 false), (161, .fixed 648 false),
  (161, .fixed 656 false), (149, .fixed 769 false), (149, .fixed 770 false), (163, .fixed 772 false), (163, .fixed 776 false),
  (163, .fixed 784 false), (147, .fixed 1153 false), (147, .fixed 1154 false), (161, .fixed 1156 false), (161, .fixed 1160 false),
  (161, .fixed 1168 false), (149, .fixed 1281 false), (149, .fixed 1282 false), (163, .fixed 1284 false), (163, .fixed 1288 false),
  (163, .fixed 1296 false), (165, .fixed 1537 false), (165, .fixed 1538 false), (179, .fixed 1540 false), (179, .fixed 1544 false),
  (179, .fixed 1552 false), (176, .fixed 7 false), (176, .fixed 11 false), (190, .fixed 13 false), (190, .fixed 14 false),
  (176, .fixed 19 false), (190, .fixed 21 false), (190, .fixed 22 false), (190, .fixed 25 false), (190, .fixed 26 false),
  (204, .fixed 28 false), (133, .fixed 896 false), (133, .fixed 1408 false), (149, .fixed 1664 false), (151, .fixed 1792 false),
  (6143, .fixed 387 true)]

def fiveTree6Node6 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix6 :=
  .leaf fiveTree6Combo6 (lpPass_from_binaryGeneric fiveTree6Shape (shapeKnown 11 fiveTree6Shape) fiveTree6Fix6
    fiveTree6Combo6 fiveTree6Slots fiveTree6Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree6Node6

end UnionClosedBoundary.FiniteMask
