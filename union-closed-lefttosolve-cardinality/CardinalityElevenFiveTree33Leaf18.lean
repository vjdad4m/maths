import CardinalityElevenFiveTree33Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree33Combo18 : ShapeLPCombo 11 := [
  (6, .score 0), (6, .score 1), (6, .score 2), (31, .score 4), (15, .score 6),
  (19, .score 7), (6, .score 8), (6, .score 9), (6, .score 10), (17, .union 88 7),
  (63, .union 135 88), (5, .union 135 89), (9, .union 135 92), (3, .union 156 71), (260, .union 208 7),
  (104, .union 208 19), (104, .union 208 21), (104, .union 208 22), (68, .union 208 23), (141, .union 208 25),
  (136, .union 208 26), (120, .union 208 27), (145, .union 208 28), (120, .union 208 29), (120, .union 208 30),
  (72, .union 208 31), (32, .union 208 89), (37, .union 208 90), (28, .union 208 92), (91, .union 208 195),
  (91, .union 208 197), (91, .union 208 198), (36, .union 208 199), (291, .union 263 208), (68, .union 275 71),
  (68, .union 277 208), (68, .union 278 208), (145, .union 280 208), (120, .union 281 208), (120, .union 282 208),
  (72, .union 283 208), (120, .union 284 208), (72, .union 285 208), (72, .union 286 208), (208, .union 323 208),
  (208, .union 325 208), (161, .union 326 208), (137, .union 327 208), (40, .union 336 208), (17, .union 387 152),
  (156, .union 387 208), (3, .union 389 154), (53, .union 389 208), (42, .union 389 327), (135, .union 390 208),
  (88, .union 391 208), (14, .union 400 208), (3, .union 408 71), (91, .union 449 208), (91, .union 450 208),
  (91, .union 452 208), (36, .union 453 208), (288, .union 519 208), (65, .union 531 208), (53, .union 533 208),
  (65, .union 534 208), (143, .union 536 208), (117, .union 537 208), (117, .union 538 208), (68, .union 539 208),
  (117, .union 540 208), (68, .union 541 208), (68, .union 542 208), (205, .union 579 208), (201, .union 581 208),
  (101, .union 582 208), (121, .union 583 208), (37, .union 592 208), (34, .union 600 208), (67, .union 643 208),
  (83, .union 645 208), (12, .union 645 533), (171, .union 646 208), (112, .union 647 208), (11, .union 656 208),
  (88, .union 705 208), (88, .union 706 208), (32, .union 707 208), (88, .union 708 208), (32, .union 709 208),
  (32, .union 710 208), (5, .union 771 25), (283, .union 771 208), (288, .union 773 208), (288, .union 774 208),
  (277, .union 775 208), (102, .union 784 208), (65, .union 785 582), (65, .union 786 208), (65, .union 788 208),
  (117, .union 792 208), (68, .union 793 208), (68, .union 794 208), (68, .union 796 208), (205, .union 833 208),
  (205, .union 834 208), (104, .union 835 208), (101, .union 836 208), (175, .union 837 208), (37, .union 838 152),
  (99, .union 838 208), (122, .union 839 208), (132, .union 897 208), (39, .union 897 582), (100, .union 898 208),
  (25, .union 898 583), (47, .union 898 835), (134, .union 899 208), (171, .union 900 208), (58, .union 901 208),
  (29, .union 901 583), (47, .union 901 836), (134, .union 902 208), (73, .union 903 208), (88, .union 960 208),
  (32, .union 961 208), (32, .union 964 208), (288, .union 1031 208), (65, .union 1043 208), (65, .union 1046 208),
  (143, .union 1048 208), (117, .union 1049 208), (117, .union 1050 208), (68, .union 1051 208), (117, .union 1052 208),
  (68, .union 1053 208), (68, .union 1054 208), (176, .union 1091 208), (205, .union 1093 208), (205, .union 1094 208),
  (111, .union 1095 208), (37, .union 1104 208), (34, .union 1112 208), (96, .union 1155 208), (36, .union 1155 836),
  (39, .union 1155 838), (147, .union 1157 208), (18, .union 1157 1095), (67, .union 1158 208), (47, .union 1158 326),
  (3, .union 1158 581), (25, .union 1158 835), (29, .union 1158 1091), (122, .union 1159 208), (11, .union 1168 208),
  (88, .union 1217 208), (88, .union 1218 208), (32, .union 1219 208), (88, .union 1220 208), (18, .union 1221 208),
  (15, .union 1221 389), (32, .union 1222 208), (288, .union 1283 208), (288, .union 1285 208), (259, .union 1286 208),
  (277, .union 1287 208), (102, .union 1296 208), (36, .union 1297 454), (28, .union 1297 1286), (65, .union 1298 208),
  (49, .union 1300 208), (15, .union 1300 1095), (117, .union 1304 208), (68, .union 1305 208), (68, .union 1306 208),
  (68, .union 1308 208), (205, .union 1345 208), (177, .union 1346 208), (107, .union 1347 208), (31, .union 1347 643),
  (205, .union 1348 208), (99, .union 1349 208), (76, .union 1349 645), (175, .union 1350 208), (122, .union 1351 208),
  (132, .union 1409 208), (32, .union 1409 962), (95, .union 1410 208), (65, .union 1410 1045), (11, .union 1410 1159),
  (125, .union 1411 208), (8, .union 1411 1347), (89, .union 1412 208), (50, .union 1412 391), (134, .union 1413 208),
  (86, .union 1414 208), (21, .union 1414 836), (6, .union 1414 1157), (141, .union 1415 208), (88, .union 1472 208),
  (32, .union 1473 208), (32, .union 1474 208), (26, .union 1476 208), (7, .union 1476 1409), (284, .union 1539 208),
  (284, .union 1541 208), (284, .union 1542 208), (273, .union 1543 208), (72, .union 1552 643), (61, .union 1553 389),
  (61, .union 1554 208), (61, .union 1556 208), (114, .union 1560 208), (64, .union 1561 208), (64, .union 1562 208),
  (64, .union 1564 208), (201, .union 1601 208), (175, .union 1602 208), (171, .union 1603 208), (181, .union 1604 208),
  (20, .union 1604 1414), (171, .union 1605 208), (171, .union 1606 208), (118, .union 1607 208), (168, .union 1665 208),
  (136, .union 1666 208), (31, .union 1666 1095), (21, .union 1667 71), (70, .union 1667 208), (39, .union 1667 390),
  (131, .union 1668 208), (37, .union 1668 344), (45, .union 1669 71), (70, .union 1669 208), (33, .union 1670 71),
  (70, .union 1670 208), (27, .union 1670 1346), (69, .union 1671 208), (85, .union 1728 208), (9, .union 1729 26),
  (4, .union 1729 208), (15, .union 1729 1669), (28, .union 1730 1347), (20, .union 1732 135), (284, .union 1793 208),
  (284, .union 1794 208), (273, .union 1795 208), (284, .union 1796 208), (273, .union 1797 208), (273, .union 1798 208),
  (238, .union 1799 208), (61, .union 1808 208), (64, .union 1816 208), (144, .union 1856 208), (26, .union 1856 451),
  (31, .union 1856 1412), (15, .union 1857 135), (145, .union 1857 208), (10, .union 1857 451), (171, .union 1858 208),
  (118, .union 1859 208), (33, .union 1860 135), (111, .union 1860 208), (27, .union 1860 1552), (118, .union 1861 208),
  (118, .union 1862 208), (41, .union 1863 208), (168, .union 1920 208), (96, .union 1921 208), (26, .union 1921 1602),
  (8, .union 1921 1732), (35, .union 1922 71), (3, .union 1922 153), (70, .union 1922 208), (22, .union 1922 647),
  (69, .union 1923 208), (130, .union 1924 208), (69, .union 1925 208), (69, .union 1926 208), (45, .union 1927 208),
  (28, .union 1984 135), (24, .union 2016 208), (1100, .known 2047), (878, .known 2046), (878, .known 2045),
  (878, .known 2043), (1000, .known 2039), (1000, .known 2015), (123, .fixed 193 false), (123, .fixed 194 false),
  (123, .fixed 196 false), (213, .fixed 321 false), (213, .fixed 322 false), (213, .fixed 324 false), (187, .fixed 385 false),
  (187, .fixed 386 false), (187, .fixed 388 false), (211, .fixed 577 false), (211, .fixed 578 false), (211, .fixed 580 false),
  (185, .fixed 641 false), (185, .fixed 642 false), (185, .fixed 644 false), (276, .fixed 769 false), (276, .fixed 770 false),
  (276, .fixed 772 false), (211, .fixed 1089 false), (211, .fixed 1090 false), (211, .fixed 1092 false), (185, .fixed 1153 false),
  (185, .fixed 1154 false), (185, .fixed 1156 false), (276, .fixed 1281 false), (276, .fixed 1282 false), (276, .fixed 1284 false),
  (273, .fixed 1537 false), (273, .fixed 1538 false), (273, .fixed 1540 false), (213, .fixed 67 false), (213, .fixed 69 false),
  (213, .fixed 70 false), (187, .fixed 131 false), (187, .fixed 133 false), (187, .fixed 134 false), (278, .fixed 259 false),
  (278, .fixed 261 false), (278, .fixed 262 false), (276, .fixed 515 false), (276, .fixed 517 false), (276, .fixed 518 false),
  (276, .fixed 1027 false), (276, .fixed 1029 false), (276, .fixed 1030 false), (40, .fixed 81 false), (40, .fixed 82 false),
  (40, .fixed 84 false), (14, .fixed 145 false), (14, .fixed 146 false), (14, .fixed 148 false), (104, .fixed 273 false),
  (104, .fixed 274 false), (104, .fixed 276 false), (102, .fixed 529 false), (102, .fixed 530 false), (102, .fixed 532 false),
  (102, .fixed 1041 false), (102, .fixed 1042 false), (102, .fixed 1044 false), (123, .fixed 448 false), (120, .fixed 704 false),
  (211, .fixed 832 false), (185, .fixed 896 false), (120, .fixed 1216 false), (211, .fixed 1344 false), (185, .fixed 1408 false),
  (208, .fixed 1600 false), (182, .fixed 1664 false), (273, .fixed 1792 false), (24596, .fixed 208 true)]

def fiveTree33Node18 : ShapeUnsat 11 fiveTree33Shape fiveTree33Fix18 :=
  .leaf fiveTree33Combo18 (lpPass_from_binaryGeneric fiveTree33Shape (shapeKnown 11 fiveTree33Shape) fiveTree33Fix18
    fiveTree33Combo18 fiveTree33Slots fiveTree33Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree33Node18

end UnionClosedBoundary.FiniteMask
