import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo10 : ShapeLPCombo 11 := [
  (7, .score 0), (7, .score 1), (7, .score 2), (16, .score 4), (16, .score 5),
  (21, .score 6), (9, .score 8), (9, .score 9), (8, .score 10), (46, .union 71 39),
  (177, .union 112 7), (99, .union 112 39), (78, .union 112 51), (78, .union 112 53), (78, .union 112 54),
  (35, .union 112 83), (35, .union 112 85), (35, .union 112 86), (35, .union 112 99), (35, .union 112 101),
  (35, .union 112 102), (15, .union 120 7), (232, .union 263 112), (148, .union 275 112), (148, .union 277 112),
  (148, .union 278 112), (92, .union 279 112), (148, .union 291 112), (148, .union 293 112), (148, .union 294 112),
  (92, .union 295 112), (64, .union 305 112), (64, .union 306 112), (64, .union 308 112), (39, .union 327 112),
  (80, .union 337 112), (21, .union 340 112), (21, .union 353 112), (21, .union 356 112), (232, .union 519 112),
  (148, .union 531 112), (128, .union 533 112), (43, .union 534 112), (21, .union 534 354), (92, .union 535 112),
  (148, .union 547 112), (148, .union 549 112), (148, .union 550 112), (92, .union 551 112), (64, .union 561 112),
  (64, .union 562 112), (64, .union 564 112), (20, .union 581 112), (105, .union 582 112), (39, .union 583 112),
  (21, .union 593 112), (21, .union 594 112), (21, .union 596 112), (21, .union 609 112), (21, .union 610 112),
  (21, .union 612 112), (218, .union 771 112), (218, .union 773 112), (218, .union 774 112), (178, .union 775 112),
  (134, .union 785 112), (134, .union 786 112), (134, .union 788 112), (75, .union 789 112), (75, .union 790 112),
  (134, .union 801 112), (100, .union 802 112), (18, .union 802 581), (75, .union 803 112), (91, .union 804 112),
  (41, .union 804 579), (75, .union 805 112), (75, .union 806 112), (51, .union 816 112), (48, .union 833 112),
  (82, .union 834 112), (22, .union 835 112), (91, .union 836 112), (22, .union 838 112), (7, .union 848 112),
  (7, .union 864 112), (240, .union 1031 112), (15, .union 1043 112), (105, .union 1043 325), (64, .union 1045 112),
  (21, .union 1045 338), (156, .union 1046 112), (63, .union 1047 112), (156, .union 1059 112), (134, .union 1061 112),
  (22, .union 1061 837), (15, .union 1062 112), (7, .union 1063 55), (95, .union 1063 112), (73, .union 1073 112),
  (73, .union 1074 112), (73, .union 1076 112), (113, .union 1091 112), (87, .union 1093 112), (113, .union 1094 112),
  (43, .union 1095 112), (6, .union 1095 534), (29, .union 1105 112), (29, .union 1106 112), (29, .union 1108 112),
  (53, .union 1121 112), (29, .union 1122 112), (29, .union 1124 112), (226, .union 1283 112), (226, .union 1285 112),
  (226, .union 1286 112), (188, .union 1287 112), (142, .union 1297 112), (142, .union 1298 112), (85, .union 1299 112),
  (138, .union 1300 112), (85, .union 1301 112), (85, .union 1302 112), (63, .union 1313 112), (25, .union 1313 323),
  (39, .union 1313 1047), (123, .union 1314 112), (85, .union 1315 112), (67, .union 1316 112), (75, .union 1316 787),
  (85, .union 1317 112), (85, .union 1318 112), (59, .union 1328 112), (99, .union 1345 112), (59, .union 1346 7),
  (40, .union 1346 112), (32, .union 1347 112), (99, .union 1348 112), (32, .union 1349 112), (32, .union 1350 112),
  (98, .union 1360 112), (16, .union 1376 112), (226, .union 1539 112), (226, .union 1541 112), (226, .union 1542 112),
  (188, .union 1543 112), (142, .union 1553 112), (73, .union 1554 71), (63, .union 1554 112), (4, .union 1554 1300),
  (85, .union 1555 112), (63, .union 1556 112), (80, .union 1556 323), (85, .union 1557 112), (85, .union 1558 112),
  (88, .union 1569 112), (20, .union 1569 1314), (143, .union 1570 112), (85, .union 1571 112), (143, .union 1572 112),
  (85, .union 1573 112), (85, .union 1574 112), (59, .union 1584 112), (74, .union 1601 112), (25, .union 1601 1569),
  (99, .union 1602 112), (32, .union 1603 112), (99, .union 1604 112), (32, .union 1605 112), (32, .union 1606 112),
  (15, .union 1616 112), (16, .union 1632 112), (226, .union 1792 112), (212, .union 1793 112), (212, .union 1794 112),
  (171, .union 1795 112), (212, .union 1796 112), (171, .union 1797 112), (171, .union 1798 112), (101, .union 1799 112),
  (88, .union 1808 112), (40, .union 1808 326), (68, .union 1809 112), (68, .union 1810 112), (68, .union 1812 112),
  (118, .union 1824 23), (11, .union 1824 112), (68, .union 1825 112), (68, .union 1826 112), (68, .union 1828 112),
  (17, .union 1856 39), (32, .union 1856 581), (37, .union 1856 1043), (15, .union 1857 112), (15, .union 1858 112),
  (15, .union 1860 112), (186, .union 1920 112), (63, .union 1920 579), (26, .union 1920 1093), (248, .union 1921 112),
  (248, .union 1922 112), (193, .union 1923 112), (248, .union 1924 112), (193, .union 1925 112), (193, .union 1926 112),
  (44, .union 1936 23), (20, .union 1936 533), (31, .union 1936 534), (36, .union 1936 581), (15, .union 1936 1313),
  (46, .union 1937 534), (11, .union 1937 1062), (2, .union 1937 1554), (72, .union 1938 1045), (2, .union 1940 804),
  (58, .union 1940 1062), (11, .union 1940 1937), (103, .union 1952 112), (43, .union 1952 833), (72, .union 1953 1062),
  (72, .union 1954 112), (55, .union 1956 326), (16, .union 1956 802), (93, .union 1984 112), (9, .union 1985 1569),
  (9, .union 1986 326), (9, .union 1988 834), (1100, .known 2047), (852, .known 2046), (852, .known 2045),
  (852, .known 2043), (1000, .known 2039), (1000, .known 1919), (176, .fixed 273 false), (176, .fixed 274 false),
  (176, .fixed 276 false), (176, .fixed 289 false), (176, .fixed 290 false), (176, .fixed 292 false), (142, .fixed 321 false),
  (142, .fixed 322 false), (142, .fixed 324 false), (176, .fixed 529 false), (176, .fixed 530 false), (176, .fixed 532 false),
  (176, .fixed 545 false), (176, .fixed 546 false), (176, .fixed 548 false), (142, .fixed 577 false), (142, .fixed 578 false),
  (142, .fixed 580 false), (182, .fixed 1041 false), (182, .fixed 1042 false), (182, .fixed 1044 false), (182, .fixed 1057 false),
  (182, .fixed 1058 false), (182, .fixed 1060 false), (148, .fixed 1089 false), (148, .fixed 1090 false), (148, .fixed 1092 false),
  (187, .fixed 19 false), (187, .fixed 21 false), (187, .fixed 22 false), (187, .fixed 35 false), (187, .fixed 37 false),
  (187, .fixed 38 false), (153, .fixed 67 false), (153, .fixed 69 false), (153, .fixed 70 false), (241, .fixed 259 false),
  (241, .fixed 261 false), (241, .fixed 262 false), (241, .fixed 515 false), (241, .fixed 517 false), (241, .fixed 518 false),
  (247, .fixed 1027 false), (247, .fixed 1029 false), (247, .fixed 1030 false), (121, .fixed 49 false), (121, .fixed 50 false),
  (121, .fixed 52 false), (88, .fixed 81 false), (88, .fixed 82 false), (88, .fixed 84 false), (88, .fixed 97 false),
  (88, .fixed 98 false), (88, .fixed 100 false), (230, .fixed 769 false), (230, .fixed 770 false), (230, .fixed 772 false),
  (236, .fixed 1281 false), (236, .fixed 1282 false), (236, .fixed 1284 false), (236, .fixed 1537 false), (236, .fixed 1538 false),
  (236, .fixed 1540 false), (111, .fixed 304 false), (77, .fixed 336 false), (77, .fixed 352 false), (111, .fixed 560 false),
  (77, .fixed 592 false), (77, .fixed 608 false), (165, .fixed 784 false), (165, .fixed 800 false), (131, .fixed 832 false),
  (117, .fixed 1072 false), (83, .fixed 1104 false), (83, .fixed 1120 false), (171, .fixed 1296 false), (171, .fixed 1312 false),
  (138, .fixed 1344 false), (171, .fixed 1552 false), (171, .fixed 1568 false), (138, .fixed 1600 false), (16867, .fixed 112 true)]

def fiveTree36Node10 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix10 :=
  .leaf fiveTree36Combo10 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix10
    fiveTree36Combo10 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node10

end UnionClosedBoundary.FiniteMask
