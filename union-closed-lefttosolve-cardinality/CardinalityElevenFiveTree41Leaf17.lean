import CardinalityElevenFiveTree41Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def fiveTree41Combo17 : ShapeLPCombo 11 := [
  (113, .score 0), (72, .score 1), (247, .score 3), (124, .score 5), (124, .score 6),
  (134, .score 8), (84, .score 9), (102, .score 10), (214, .union 67 41), (315, .union 76 35),
  (468, .union 113 11), (818, .union 113 74), (511, .union 120 11), (37, .union 120 67), (953, .union 259 44),
  (301, .union 259 76), (512, .union 259 77), (1523, .union 265 35), (63, .union 265 42), (138, .union 265 44),
  (652, .union 265 45), (1013, .union 265 46), (1586, .union 265 67), (790, .union 265 76), (1013, .union 265 78),
  (1476, .union 265 97), (1757, .union 265 98), (1103, .union 265 99), (538, .union 265 104), (548, .union 265 108),
  (2264, .union 265 112), (372, .union 265 113), (2116, .union 265 114), (1238, .union 265 115), (559, .union 265 124),
  (194, .union 266 42), (80, .union 266 74), (139, .union 266 77), (97, .union 266 113), (467, .union 352 328),
  (144, .union 354 269), (3, .union 354 353), (372, .union 370 369), (206, .union 515 270), (858, .union 515 352),
  (187, .union 521 323), (711, .union 521 354), (600, .union 522 368), (361, .union 523 269), (1013, .union 524 291),
  (51, .union 547 354), (799, .union 547 368), (274, .union 552 547), (377, .union 556 332), (203, .union 558 265),
  (386, .union 579 270), (162, .union 579 368), (579, .union 579 522), (57, .union 579 556), (207, .union 584 552),
  (257, .union 586 515), (203, .union 590 265), (1335, .union 608 268), (187, .union 608 369), (34, .union 608 524),
  (121, .union 608 526), (1000, .union 609 526), (808, .union 610 525), (315, .union 611 527), (21, .union 624 332),
  (521, .union 624 588), (804, .union 625 323), (253, .union 625 526), (257, .union 626 554), (330, .union 769 270),
  (467, .union 769 296), (337, .union 769 552), (553, .union 769 610), (1145, .union 770 265), (641, .union 771 42),
  (163, .union 771 44), (475, .union 800 556), (909, .union 801 265), (1270, .union 802 265), (203, .union 803 15),
  (1606, .union 832 265), (618, .union 834 73), (317, .union 834 266), (92, .union 835 782), (553, .union 864 780),
  (1349, .union 1027 265), (640, .union 1027 524), (229, .union 1033 771), (940, .union 1034 800), (127, .union 1037 778),
  (411, .union 1037 833), (309, .union 1037 834), (506, .union 1059 880), (45, .union 1064 835), (270, .union 1064 1033),
  (1298, .union 1091 265), (419, .union 1096 776), (270, .union 1096 1033), (568, .union 1120 1036), (373, .union 1120 1064),
  (368, .union 1121 880), (822, .union 1122 770), (90, .union 1122 771), (249, .union 1136 771), (88, .union 1136 800),
  (1207, .union 1136 1038), (194, .union 1137 1035), (364, .union 1137 1068), (86, .union 1138 833), (379, .union 1138 1068),
  (772, .union 1281 14), (217, .union 1281 15), (545, .union 1281 353), (696, .union 1282 15), (404, .union 1282 41),
  (457, .union 1282 300), (281, .union 1282 627), (1207, .union 1283 626), (103, .union 1288 800), (515, .union 1288 1120),
  (266, .union 1312 780), (26, .union 1312 834), (253, .union 1312 864), (679, .union 1312 1036), (126, .union 1312 1122),
  (743, .union 1313 265), (1103, .union 1314 265), (151, .union 1344 44), (1174, .union 1344 265), (743, .union 1345 265),
  (1103, .union 1346 265), (311, .union 1376 1036), (22, .union 1376 1281), (66, .union 1392 835), (156, .union 1392 1122),
  (1475, .union 1537 265), (126, .union 1537 1312), (306, .union 1537 1376), (388, .union 1538 588), (91, .union 1538 1066),
  (91, .union 1538 1098), (743, .union 1538 1100), (225, .union 1538 1121), (652, .union 1538 1292), (611, .union 1539 584),
  (54, .union 1539 625), (545, .union 1539 1138), (449, .union 1539 1392), (21, .union 1544 323), (797, .union 1544 515),
  (152, .union 1544 1344), (91, .union 1545 1120), (452, .union 1546 265), (1103, .union 1548 265), (441, .union 1550 265),
  (576, .union 1568 13), (1252, .union 1568 265), (1194, .union 1569 265), (1555, .union 1570 265), (552, .union 1571 370),
  (1828, .union 1600 265), (1194, .union 1601 265), (1555, .union 1602 265), (200, .union 1603 624), (225, .union 1603 776),
  (126, .union 1603 1039), (1091, .union 1632 265), (76, .union 1634 370), (349, .union 1634 1137), (1222, .union 1648 265),
  (412, .union 1650 833), (674, .union 1792 13), (661, .union 1792 14), (15, .union 1792 527), (103, .union 1792 776),
  (302, .union 1792 1136), (56, .union 1793 269), (1047, .union 1793 624), (1464, .union 1794 265), (441, .union 1795 265),
  (1000, .union 1824 265), (205, .union 1826 525), (110, .union 1826 1034), (236, .union 1856 13), (424, .union 1856 265),
  (340, .union 1856 547), (88, .union 1858 626), (227, .union 1858 1138), (1834, .union 1920 265), (59, .union 1920 332),
  (223, .union 1920 624), (333, .union 1921 14), (792, .union 1921 1059), (112, .union 1921 1138), (1679, .union 1922 265),
  (430, .union 1923 265), (1111, .union 1952 265), (281, .union 1954 579), (1111, .union 1984 265), (40, .union 1986 778),
  (241, .union 1986 1121), (11000, .known 2047), (7637, .known 2046), (8479, .known 2045), (10000, .known 2043),
  (10000, .known 2031), (10000, .known 1919), (1406, .fixed 289 false), (1686, .fixed 290 false), (1406, .fixed 321 false),
  (1686, .fixed 322 false), (1757, .fixed 545 false), (2038, .fixed 546 false), (1757, .fixed 577 false), (2038, .fixed 578 false),
  (1628, .fixed 1057 false), (1908, .fixed 1058 false), (1628, .fixed 1089 false), (1908, .fixed 1090 false), (54910, .fixed 265 true)]

def fiveTree41Node17 : ShapeUnsat 11 fiveTree41Shape fiveTree41Fix17 :=
  .leaf fiveTree41Combo17 (lpPass_from_binaryGeneric fiveTree41Shape (shapeKnown 11 fiveTree41Shape) fiveTree41Fix17
    fiveTree41Combo17 fiveTree41Slots fiveTree41Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms fiveTree41Node17

end UnionClosedBoundary.FiniteMask
