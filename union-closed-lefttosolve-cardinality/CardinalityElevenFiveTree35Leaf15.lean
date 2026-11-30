import CardinalityElevenFiveTree35Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree35Combo15 : ShapeLPCombo 11 := [
  (8, .score 0), (8, .score 1), (8, .score 2), (22, .score 4), (22, .score 5),
  (9, .score 7), (8, .score 8), (8, .score 9), (8, .score 10), (91, .union 56 23),
  (91, .union 56 39), (14, .union 60 58), (210, .union 135 56), (78, .union 147 56), (78, .union 149 56),
  (78, .union 150 56), (78, .union 163 56), (78, .union 165 56), (78, .union 166 56), (76, .union 180 56),
  (14, .union 184 58), (1, .union 184 60), (223, .union 263 56), (91, .union 275 56), (91, .union 277 56),
  (91, .union 278 56), (91, .union 291 56), (91, .union 293 56), (91, .union 294 56), (15, .union 295 56),
  (13, .union 312 60), (15, .union 312 279), (210, .union 387 56), (210, .union 389 56), (210, .union 390 56),
  (162, .union 391 56), (78, .union 401 56), (78, .union 402 56), (122, .union 404 56), (78, .union 417 56),
  (78, .union 418 56), (78, .union 420 56), (223, .union 519 56), (91, .union 531 56), (91, .union 533 56),
  (91, .union 534 56), (15, .union 535 56), (91, .union 547 56), (91, .union 549 56), (91, .union 550 56),
  (15, .union 551 56), (14, .union 568 57), (210, .union 643 56), (210, .union 645 56), (210, .union 646 56),
  (162, .union 647 56), (78, .union 657 56), (78, .union 658 56), (78, .union 660 56), (78, .union 673 56),
  (78, .union 674 56), (78, .union 676 56), (223, .union 771 56), (223, .union 773 56), (223, .union 774 56),
  (177, .union 775 56), (91, .union 785 56), (91, .union 786 56), (91, .union 788 56), (15, .union 790 56),
  (91, .union 801 56), (91, .union 802 56), (15, .union 803 56), (91, .union 804 56), (15, .union 805 56),
  (15, .union 806 56), (210, .union 897 56), (210, .union 898 56), (162, .union 899 56), (210, .union 900 56),
  (162, .union 901 56), (162, .union 902 56), (78, .union 912 56), (78, .union 928 56), (223, .union 1031 56),
  (91, .union 1043 56), (91, .union 1045 56), (91, .union 1046 56), (91, .union 1059 56), (91, .union 1061 56),
  (91, .union 1062 56), (15, .union 1063 56), (14, .union 1080 57), (14, .union 1080 568), (210, .union 1155 56),
  (210, .union 1157 56), (210, .union 1158 56), (162, .union 1159 56), (78, .union 1169 56), (78, .union 1170 56),
  (78, .union 1172 56), (78, .union 1185 56), (78, .union 1186 56), (122, .union 1188 56), (223, .union 1283 56),
  (223, .union 1285 56), (223, .union 1286 56), (177, .union 1287 56), (91, .union 1297 56), (91, .union 1298 56),
  (15, .union 1299 56), (91, .union 1300 56), (15, .union 1301 56), (15, .union 1302 56), (91, .union 1313 56),
  (91, .union 1314 56), (15, .union 1315 56), (91, .union 1316 56), (15, .union 1317 56), (15, .union 1318 56),
  (62, .union 1328 56), (210, .union 1409 56), (210, .union 1410 56), (162, .union 1411 56), (210, .union 1412 56),
  (162, .union 1413 56), (162, .union 1414 56), (66, .union 1415 787), (15, .union 1415 1047), (78, .union 1424 56),
  (78, .union 1440 56), (223, .union 1539 56), (223, .union 1541 56), (223, .union 1542 56), (177, .union 1543 56),
  (91, .union 1553 56), (91, .union 1554 56), (15, .union 1555 56), (91, .union 1556 56), (15, .union 1557 56),
  (15, .union 1558 56), (91, .union 1569 56), (91, .union 1570 56), (15, .union 1571 56), (91, .union 1572 56),
  (15, .union 1573 56), (15, .union 1574 56), (210, .union 1665 56), (210, .union 1666 56), (162, .union 1667 56),
  (210, .union 1668 56), (162, .union 1669 56), (162, .union 1670 56), (82, .union 1671 787), (78, .union 1680 56),
  (78, .union 1696 56), (223, .union 1793 56), (223, .union 1794 56), (177, .union 1795 56), (223, .union 1796 56),
  (177, .union 1797 56), (177, .union 1798 56), (100, .union 1799 56), (91, .union 1808 56), (15, .union 1809 56),
  (15, .union 1810 56), (15, .union 1812 56), (91, .union 1824 56), (15, .union 1825 56), (15, .union 1826 56),
  (15, .union 1828 56), (210, .union 1920 56), (162, .union 1921 56), (162, .union 1922 56), (82, .union 1923 56),
  (162, .union 1924 56), (82, .union 1925 56), (82, .union 1926 56), (246, .union 1984 56), (182, .union 1985 56),
  (182, .union 1986 56), (182, .union 1988 56), (15, .union 1990 789), (1100, .known 2047), (838, .known 2046),
  (838, .known 2045), (838, .known 2043), (1000, .known 2039), (1000, .known 1983), (126, .fixed 145 false),
  (126, .fixed 146 false), (126, .fixed 148 false), (126, .fixed 161 false), (126, .fixed 162 false), (126, .fixed 164 false),
  (136, .fixed 273 false), (136, .fixed 274 false), (136, .fixed 276 false), (136, .fixed 289 false), (136, .fixed 290 false),
  (136, .fixed 292 false), (136, .fixed 529 false), (136, .fixed 530 false), (136, .fixed 532 false), (136, .fixed 545 false),
  (136, .fixed 546 false), (136, .fixed 548 false), (136, .fixed 1041 false), (136, .fixed 1042 false), (136, .fixed 1044 false),
  (136, .fixed 1057 false), (136, .fixed 1058 false), (136, .fixed 1060 false), (229, .fixed 385 false), (229, .fixed 386 false),
  (229, .fixed 388 false), (229, .fixed 641 false), (229, .fixed 642 false), (229, .fixed 644 false), (238, .fixed 769 false),
  (238, .fixed 770 false), (238, .fixed 772 false), (229, .fixed 1153 false), (229, .fixed 1154 false), (229, .fixed 1156 false),
  (238, .fixed 1281 false), (238, .fixed 1282 false), (238, .fixed 1284 false), (238, .fixed 1537 false), (238, .fixed 1538 false),
  (238, .fixed 1540 false), (229, .fixed 131 false), (229, .fixed 133 false), (229, .fixed 134 false), (238, .fixed 259 false),
  (238, .fixed 261 false), (238, .fixed 262 false), (238, .fixed 515 false), (238, .fixed 517 false), (238, .fixed 518 false),
  (238, .fixed 1027 false), (238, .fixed 1029 false), (238, .fixed 1030 false), (126, .fixed 400 false), (126, .fixed 416 false),
  (126, .fixed 656 false), (126, .fixed 672 false), (136, .fixed 784 false), (136, .fixed 800 false), (126, .fixed 1168 false),
  (126, .fixed 1184 false), (136, .fixed 1296 false), (136, .fixed 1312 false), (136, .fixed 1552 false), (136, .fixed 1568 false),
  (136, .fixed 19 false), (136, .fixed 21 false), (136, .fixed 22 false), (136, .fixed 35 false), (136, .fixed 37 false),
  (136, .fixed 38 false), (229, .fixed 896 false), (229, .fixed 1408 false), (229, .fixed 1664 false), (238, .fixed 1792 false),
  (23, .fixed 176 false), (33, .fixed 304 false), (33, .fixed 560 false), (33, .fixed 1072 false), (33, .fixed 49 false),
  (33, .fixed 50 false), (33, .fixed 52 false), (238, .fixed 7 false), (18701, .fixed 56 true)]

def fiveTree35Node15 : ShapeUnsat 11 fiveTree35Shape fiveTree35Fix15 :=
  .leaf fiveTree35Combo15 (lpPass_from_binaryGeneric fiveTree35Shape (shapeKnown 11 fiveTree35Shape) fiveTree35Fix15
    fiveTree35Combo15 fiveTree35Slots fiveTree35Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree35Node15

end UnionClosedBoundary.FiniteMask
