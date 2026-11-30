import CardinalityElevenFiveTree36Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree36Combo7 : ShapeLPCombo 11 := [
  (10, .score 0), (10, .score 1), (11, .score 2), (11, .score 4), (11, .score 5),
  (11, .score 6), (11, .score 8), (11, .score 9), (11, .score 10), (17, .union 83 39),
  (74, .union 120 39), (80, .union 121 54), (24, .union 121 85), (9, .union 122 121), (11, .union 124 23),
  (10, .union 124 51), (11, .union 124 54), (14, .union 124 71), (13, .union 124 122), (13, .union 263 53),
  (30, .union 263 120), (20, .union 277 99), (81, .union 277 102), (101, .union 278 113), (77, .union 291 85),
  (101, .union 531 325), (12, .union 533 53), (73, .union 533 376), (101, .union 534 51), (91, .union 624 547),
  (91, .union 816 581), (80, .union 848 519), (11, .union 1031 533), (100, .union 1031 632), (111, .union 1043 579),
  (101, .union 1045 550), (101, .union 1046 771), (76, .union 1059 53), (32, .union 1059 519), (4, .union 1059 533),
  (15, .union 1061 547), (86, .union 1061 774), (15, .union 1062 549), (10, .union 1091 581), (101, .union 1091 773),
  (15, .union 1093 774), (86, .union 1093 1062), (5, .union 1094 547), (86, .union 1094 549), (10, .union 1094 771),
  (91, .union 1136 71), (51, .union 1283 86), (60, .union 1285 114), (41, .union 1285 116), (7, .union 1286 71),
  (91, .union 1360 99), (50, .union 1376 86), (41, .union 1376 1286), (101, .union 1539 294), (10, .union 1539 1286),
  (20, .union 1541 102), (34, .union 1541 291), (47, .union 1541 323), (41, .union 1542 114), (60, .union 1542 1283),
  (68, .union 1584 263), (23, .union 1584 275), (89, .union 1616 275), (2, .union 1616 1328), (91, .union 1632 368),
  (60, .union 1793 101), (10, .union 1793 531), (31, .union 1793 582), (101, .union 1794 326), (20, .union 1796 39),
  (70, .union 1796 582), (41, .union 1808 101), (50, .union 1808 116), (91, .union 1824 122), (67, .union 1856 293),
  (94, .union 1920 83), (34, .union 1920 293), (65, .union 1920 323), (89, .union 1921 1328), (24, .union 1921 1856),
  (10, .union 1922 54), (11, .union 1922 848), (91, .union 1922 864), (100, .union 1924 23), (16, .union 1936 120),
  (41, .union 1936 124), (43, .union 1936 1286), (73, .union 1952 120), (27, .union 1952 376), (100, .union 1984 1144),
  (1100, .known 2047), (785, .known 2046), (785, .known 2045), (761, .known 2043), (1000, .known 2039),
  (1000, .known 1919), (169, .fixed 273 false), (169, .fixed 274 false), (161, .fixed 276 false), (169, .fixed 289 false),
  (169, .fixed 290 false), (161, .fixed 292 false), (169, .fixed 321 false), (169, .fixed 322 false), (161, .fixed 324 false),
  (169, .fixed 529 false), (169, .fixed 530 false), (161, .fixed 532 false), (169, .fixed 545 false), (169, .fixed 546 false),
  (161, .fixed 548 false), (169, .fixed 577 false), (169, .fixed 578 false), (161, .fixed 580 false), (169, .fixed 1041 false),
  (169, .fixed 1042 false), (161, .fixed 1044 false), (169, .fixed 1057 false), (169, .fixed 1058 false), (161, .fixed 1060 false),
  (169, .fixed 1089 false), (169, .fixed 1090 false), (161, .fixed 1092 false), (177, .fixed 19 false), (169, .fixed 21 false),
  (169, .fixed 22 false), (177, .fixed 35 false), (169, .fixed 37 false), (169, .fixed 38 false), (177, .fixed 67 false),
  (169, .fixed 69 false), (169, .fixed 70 false), (177, .fixed 259 false), (169, .fixed 261 false), (169, .fixed 262 false),
  (177, .fixed 515 false), (169, .fixed 517 false), (169, .fixed 518 false), (177, .fixed 1027 false), (169, .fixed 1029 false),
  (169, .fixed 1030 false), (169, .fixed 49 false), (169, .fixed 50 false), (161, .fixed 52 false), (169, .fixed 81 false),
  (169, .fixed 82 false), (161, .fixed 84 false), (169, .fixed 97 false), (169, .fixed 98 false), (161, .fixed 100 false),
  (169, .fixed 769 false), (169, .fixed 770 false), (161, .fixed 772 false), (169, .fixed 1281 false), (169, .fixed 1282 false),
  (161, .fixed 1284 false), (169, .fixed 1537 false), (169, .fixed 1538 false), (161, .fixed 1540 false), (161, .fixed 304 false),
  (161, .fixed 336 false), (161, .fixed 352 false), (161, .fixed 560 false), (161, .fixed 592 false), (161, .fixed 608 false),
  (161, .fixed 784 false), (161, .fixed 800 false), (161, .fixed 832 false), (161, .fixed 1072 false), (161, .fixed 1104 false),
  (161, .fixed 1120 false), (161, .fixed 1296 false), (161, .fixed 1312 false), (161, .fixed 1344 false), (161, .fixed 1552 false),
  (161, .fixed 1568 false), (161, .fixed 1600 false), (161, .fixed 112 false), (161, .fixed 1792 false), (177, .fixed 7 false),
  (101, .fixed 305 false), (101, .fixed 306 false), (91, .fixed 308 false), (101, .fixed 337 false), (101, .fixed 338 false),
  (91, .fixed 340 false), (101, .fixed 353 false), (101, .fixed 354 false), (91, .fixed 356 false), (101, .fixed 561 false),
  (101, .fixed 562 false), (91, .fixed 564 false), (101, .fixed 593 false), (101, .fixed 594 false), (91, .fixed 596 false),
  (101, .fixed 609 false), (101, .fixed 610 false), (91, .fixed 612 false), (101, .fixed 785 false), (101, .fixed 786 false),
  (91, .fixed 788 false), (101, .fixed 801 false), (101, .fixed 802 false), (91, .fixed 804 false), (101, .fixed 833 false),
  (101, .fixed 834 false), (91, .fixed 836 false), (101, .fixed 1073 false), (101, .fixed 1074 false), (91, .fixed 1076 false),
  (101, .fixed 1105 false), (101, .fixed 1106 false), (91, .fixed 1108 false), (101, .fixed 1121 false), (101, .fixed 1122 false),
  (91, .fixed 1124 false), (101, .fixed 1297 false), (101, .fixed 1298 false), (91, .fixed 1300 false), (101, .fixed 1313 false),
  (101, .fixed 1314 false), (91, .fixed 1316 false), (101, .fixed 1345 false), (101, .fixed 1346 false), (91, .fixed 1348 false),
  (101, .fixed 1553 false), (101, .fixed 1554 false), (91, .fixed 1556 false), (101, .fixed 1569 false), (101, .fixed 1570 false),
  (91, .fixed 1572 false), (101, .fixed 1601 false), (101, .fixed 1602 false), (91, .fixed 1604 false)]

def fiveTree36Node7 : ShapeUnsat 11 fiveTree36Shape fiveTree36Fix7 :=
  .leaf fiveTree36Combo7 (lpPass_from_binaryGeneric fiveTree36Shape (shapeKnown 11 fiveTree36Shape) fiveTree36Fix7
    fiveTree36Combo7 fiveTree36Slots fiveTree36Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree36Node7

end UnionClosedBoundary.FiniteMask
