import CardinalityElevenSevenTree9Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree9Combo19 : ShapeLPCombo 11 := [
  (13, .score 0), (7, .score 1), (7, .score 2), (7, .score 3), (7, .score 4),
  (33, .score 6), (8, .score 8), (8, .score 9), (10, .score 10), (13, .union 78 23),
  (166, .union 97 15), (146, .union 97 23), (165, .union 97 27), (149, .union 97 29), (90, .union 97 30),
  (162, .union 97 31), (20, .union 97 86), (16, .union 97 92), (32, .union 98 29), (5, .union 98 92),
  (21, .union 100 90), (63, .union 102 97), (59, .union 106 97), (59, .union 108 97), (21, .union 114 108),
  (21, .union 114 113), (59, .union 116 97), (21, .union 116 106), (21, .union 120 105), (13, .union 122 118),
  (14, .union 124 23), (184, .union 263 97), (185, .union 267 97), (185, .union 269 97), (185, .union 270 97),
  (60, .union 270 112), (141, .union 271 97), (185, .union 275 97), (185, .union 277 97), (185, .union 278 97),
  (7, .union 278 120), (141, .union 279 97), (183, .union 281 97), (3, .union 281 103), (213, .union 282 97),
  (11, .union 282 110), (21, .union 282 114), (112, .union 283 97), (182, .union 284 97), (10, .union 284 102),
  (53, .union 284 120), (142, .union 285 97), (215, .union 286 97), (72, .union 287 97), (3, .union 326 97),
  (4, .union 330 97), (4, .union 332 97), (4, .union 338 97), (4, .union 340 97), (5, .union 344 97),
  (36, .union 352 30), (3, .union 353 30), (63, .union 354 97), (63, .union 356 97), (64, .union 360 97),
  (12, .union 368 30), (52, .union 368 278), (184, .union 519 97), (1, .union 519 353), (3, .union 523 78),
  (183, .union 523 97), (183, .union 525 97), (3, .union 525 352), (193, .union 526 97), (53, .union 526 98),
  (132, .union 527 97), (3, .union 531 78), (183, .union 531 97), (183, .union 533 97), (3, .union 533 352),
  (174, .union 534 97), (143, .union 535 97), (181, .union 537 97), (6, .union 537 102), (174, .union 538 97),
  (72, .union 538 100), (144, .union 539 97), (180, .union 540 97), (2, .union 540 110), (64, .union 540 352),
  (144, .union 541 97), (216, .union 542 97), (74, .union 543 97), (4, .union 582 97), (5, .union 586 97),
  (5, .union 588 97), (5, .union 594 97), (5, .union 596 97), (6, .union 600 97), (6, .union 608 27),
  (31, .union 608 283), (71, .union 608 534), (64, .union 610 97), (64, .union 612 97), (65, .union 616 97),
  (34, .union 624 15), (8, .union 624 23), (23, .union 624 30), (211, .union 771 97), (169, .union 773 97),
  (229, .union 774 97), (122, .union 775 97), (170, .union 777 97), (230, .union 778 97), (121, .union 779 97),
  (2, .union 779 101), (224, .union 780 97), (6, .union 780 98), (123, .union 781 97), (196, .union 782 97),
  (50, .union 783 97), (170, .union 785 97), (230, .union 786 97), (121, .union 787 97), (2, .union 787 101),
  (224, .union 788 97), (6, .union 788 100), (123, .union 789 97), (196, .union 790 97), (50, .union 791 97),
  (230, .union 792 97), (119, .union 793 97), (5, .union 793 100), (197, .union 794 97), (51, .union 795 97),
  (197, .union 796 97), (51, .union 797 97), (137, .union 798 97), (49, .union 832 97), (49, .union 864 97),
  (170, .union 1031 97), (209, .union 1035 97), (171, .union 1037 97), (225, .union 1038 97), (5, .union 1038 100),
  (124, .union 1039 97), (171, .union 1043 97), (171, .union 1045 97), (206, .union 1046 97), (24, .union 1046 98),
  (124, .union 1047 97), (172, .union 1049 97), (231, .union 1050 97), (117, .union 1051 97), (8, .union 1051 100),
  (228, .union 1052 97), (3, .union 1052 100), (100, .union 1053 97), (20, .union 1053 99), (5, .union 1053 609),
  (198, .union 1054 97), (96, .union 1120 30), (49, .union 1122 97), (49, .union 1124 97), (50, .union 1128 97),
  (19, .union 1136 23), (20, .union 1136 29), (11, .union 1136 527), (154, .union 1283 97), (154, .union 1285 97),
  (214, .union 1286 97), (104, .union 1287 97), (155, .union 1289 97), (214, .union 1290 97), (105, .union 1291 97),
  (214, .union 1292 97), (105, .union 1293 97), (177, .union 1294 97), (155, .union 1297 97), (214, .union 1298 97),
  (105, .union 1299 97), (214, .union 1300 97), (105, .union 1301 97), (177, .union 1302 97), (215, .union 1304 97),
  (106, .union 1305 97), (178, .union 1306 97), (29, .union 1307 97), (178, .union 1308 97), (115, .union 1310 97),
  (37, .union 1344 97), (34, .union 1376 97), (155, .union 1539 97), (155, .union 1541 97), (215, .union 1542 97),
  (105, .union 1543 97), (156, .union 1545 97), (215, .union 1546 97), (106, .union 1547 97), (215, .union 1548 97),
  (106, .union 1549 97), (179, .union 1550 97), (29, .union 1551 97), (156, .union 1553 97), (215, .union 1554 97),
  (106, .union 1555 97), (215, .union 1556 97), (106, .union 1557 97), (179, .union 1558 97), (216, .union 1560 97),
  (107, .union 1561 97), (180, .union 1562 97), (31, .union 1563 97), (180, .union 1564 97), (31, .union 1565 27),
  (116, .union 1566 97), (38, .union 1600 97), (35, .union 1632 97), (75, .union 1648 97), (213, .union 1792 97),
  (42, .union 1793 97), (98, .union 1793 104), (199, .union 1794 97), (86, .union 1795 97), (199, .union 1796 97),
  (86, .union 1797 97), (159, .union 1798 97), (6, .union 1799 97), (200, .union 1800 97), (87, .union 1801 97),
  (159, .union 1802 97), (7, .union 1803 97), (159, .union 1804 97), (200, .union 1808 97), (87, .union 1809 97),
  (159, .union 1810 97), (159, .union 1812 97), (92, .union 1814 97), (160, .union 1816 97), (8, .union 1817 97),
  (94, .union 1818 97), (94, .union 1820 97), (258, .union 1920 97), (1, .union 1920 122), (43, .union 1921 97),
  (15, .union 1921 101), (23, .union 1921 104), (60, .union 1921 112), (18, .union 1921 114), (232, .union 1922 97),
  (92, .union 1923 97), (232, .union 1924 97), (41, .union 1925 97), (52, .union 1925 1055), (178, .union 1926 97),
  (233, .union 1928 97), (94, .union 1929 97), (179, .union 1930 97), (179, .union 1932 97), (233, .union 1936 97),
  (94, .union 1937 97), (179, .union 1938 97), (179, .union 1940 97), (180, .union 1944 97), (1100, .known 2047),
  (721, .known 2046), (860, .known 2045), (860, .known 2043), (861, .known 2039), (861, .known 2031),
  (1000, .known 2015), (1000, .known 1919), (201, .fixed 259 false), (201, .fixed 261 false), (247, .fixed 262 false),
  (202, .fixed 265 false), (248, .fixed 266 false), (248, .fixed 268 false), (202, .fixed 273 false), (248, .fixed 274 false),
  (248, .fixed 276 false), (249, .fixed 280 false), (202, .fixed 515 false), (202, .fixed 517 false), (248, .fixed 518 false),
  (203, .fixed 521 false), (249, .fixed 522 false), (249, .fixed 524 false), (203, .fixed 529 false), (249, .fixed 530 false),
  (249, .fixed 532 false), (249, .fixed 536 false), (190, .fixed 1027 false), (190, .fixed 1029 false), (236, .fixed 1030 false),
  (191, .fixed 1033 false), (237, .fixed 1034 false), (237, .fixed 1036 false), (191, .fixed 1041 false), (237, .fixed 1042 false),
  (237, .fixed 1044 false), (238, .fixed 1048 false), (190, .fixed 769 false), (236, .fixed 770 false), (236, .fixed 772 false),
  (236, .fixed 776 false), (236, .fixed 784 false), (178, .fixed 1281 false), (224, .fixed 1282 false), (224, .fixed 1284 false),
  (225, .fixed 1288 false), (225, .fixed 1296 false), (179, .fixed 1537 false), (225, .fixed 1538 false), (225, .fixed 1540 false),
  (226, .fixed 1544 false), (226, .fixed 1552 false), (14, .fixed 321 false), (60, .fixed 322 false), (60, .fixed 324 false),
  (61, .fixed 328 false), (61, .fixed 336 false), (15, .fixed 577 false), (61, .fixed 578 false), (61, .fixed 580 false),
  (62, .fixed 584 false), (62, .fixed 592 false), (3, .fixed 1089 false), (50, .fixed 1090 false), (50, .fixed 1092 false),
  (50, .fixed 1096 false), (50, .fixed 1104 false), (213, .fixed 7 false), (214, .fixed 11 false), (214, .fixed 13 false),
  (260, .fixed 14 false), (214, .fixed 19 false), (214, .fixed 21 false), (260, .fixed 22 false), (215, .fixed 25 false),
  (261, .fixed 26 false), (261, .fixed 28 false), (27, .fixed 67 false), (27, .fixed 69 false), (73, .fixed 70 false),
  (27, .fixed 73 false), (73, .fixed 74 false), (73, .fixed 76 false), (27, .fixed 81 false), (73, .fixed 82 false),
  (73, .fixed 84 false), (74, .fixed 88 false), (26028, .fixed 97 true)]

def sevenTree9Node19 : ShapeUnsat 11 sevenTree9Shape sevenTree9Fix19 :=
  .leaf sevenTree9Combo19 (lpPass_from_elevenFast sevenTree9Shape (shapeKnown 11 sevenTree9Shape) sevenTree9Fix19
    sevenTree9Combo19 sevenTree9Slots sevenTree9Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree9Node19

end UnionClosedBoundary.FiniteMask
