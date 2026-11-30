import CardinalityElevenSixTree22Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree22Combo1 : ShapeLPCombo 11 := [
  (5, .score 0), (5, .score 1), (21, .score 3), (21, .score 5), (21, .score 7),
  (14, .score 9), (14, .score 10), (37, .union 131 42), (77, .union 138 35), (42, .union 139 50),
  (110, .union 140 35), (85, .union 141 51), (23, .union 142 50), (61, .union 142 51), (15, .union 143 47),
  (25, .union 143 50), (77, .union 161 13), (63, .union 162 13), (14, .union 162 14), (110, .union 176 14),
  (54, .union 177 15), (35, .union 178 14), (49, .union 178 61), (40, .union 179 42), (85, .union 193 45),
  (57, .union 193 46), (43, .union 193 61), (37, .union 193 62), (77, .union 194 41), (110, .union 194 44),
  (34, .union 194 58), (28, .union 195 46), (72, .union 195 57), (128, .union 195 60), (110, .union 200 49),
  (85, .union 201 50), (25, .union 203 47), (102, .union 204 49), (36, .union 205 43), (1, .union 206 35),
  (12, .union 206 57), (38, .union 207 51), (43, .union 241 11), (85, .union 515 225), (44, .union 515 242),
  (66, .union 524 131), (11, .union 552 13), (11, .union 560 524), (29, .union 561 242), (45, .union 562 241),
  (91, .union 562 525), (11, .union 672 515), (42, .union 704 523), (58, .union 704 563), (32, .union 707 15),
  (79, .union 707 524), (77, .union 1027 137), (110, .union 1027 224), (36, .union 1027 227), (51, .union 1035 240),
  (49, .union 1035 561), (145, .union 1036 560), (11, .union 1036 704), (49, .union 1037 561), (57, .union 1037 643),
  (15, .union 1037 706), (128, .union 1038 706), (19, .union 1039 242), (92, .union 1039 547), (100, .union 1059 527),
  (52, .union 1155 525), (48, .union 1155 1074), (11, .union 1160 515), (85, .union 1216 11), (71, .union 1216 13),
  (59, .union 1217 526), (84, .union 1217 1072), (84, .union 1218 526), (16, .union 1218 561), (26, .union 1218 1072),
  (68, .union 1219 1073), (43, .union 1219 1074), (45, .union 1537 11), (62, .union 1537 14), (28, .union 1537 131),
  (17, .union 1537 1218), (17, .union 1538 131), (85, .union 1538 226), (1, .union 1538 705), (55, .union 1538 1073),
  (11, .union 1538 1184), (76, .union 1539 240), (38, .union 1539 243), (44, .union 1539 704), (11, .union 1544 648),
  (45, .union 1544 1072), (15, .union 1545 1074), (15, .union 1546 1075), (58, .union 1548 1075), (8, .union 1549 562),
  (8, .union 1550 1074), (45, .union 1568 515), (11, .union 1568 527), (1, .union 1568 704), (15, .union 1569 15),
  (15, .union 1570 15), (15, .union 1584 11), (43, .union 1584 643), (8, .union 1585 515), (9, .union 1664 49),
  (47, .union 1664 50), (15, .union 1665 1038), (15, .union 1666 51), (6, .union 1728 43), (53, .union 1728 563),
  (8, .union 1729 1074), (8, .union 1730 547), (110, .union 1792 56), (38, .union 1792 63), (5, .union 1792 241),
  (11, .union 1792 1064), (37, .union 1792 1075), (50, .union 1793 58), (55, .union 1793 62), (40, .union 1793 131),
  (42, .union 1793 163), (15, .union 1793 203), (21, .union 1794 51), (40, .union 1794 59), (31, .union 1794 177),
  (85, .union 1794 202), (26, .union 1794 204), (57, .union 1795 205), (3, .union 1795 227), (79, .union 1795 705),
  (22, .union 1795 1037), (22, .union 1795 1074), (35, .union 1800 206), (2, .union 1800 1027), (21, .union 1800 1073),
  (8, .union 1801 515), (8, .union 1802 1027), (58, .union 1804 15), (2, .union 1804 705), (58, .union 1824 523),
  (8, .union 1825 515), (8, .union 1826 1537), (60, .union 1840 705), (44, .union 1920 206), (15, .union 1920 515),
  (8, .union 1921 51), (8, .union 1922 1537), (53, .union 1984 15), (8, .union 1984 1586), (1100, .known 2047),
  (899, .known 2046), (899, .known 2045), (1000, .known 2043), (1000, .known 2031), (1000, .known 1983),
  (1000, .known 1791), (122, .fixed 521 false), (122, .fixed 522 false), (122, .fixed 545 false), (122, .fixed 546 false),
  (122, .fixed 641 false), (122, .fixed 642 false), (122, .fixed 1033 false), (122, .fixed 1034 false), (122, .fixed 1057 false),
  (122, .fixed 1058 false), (122, .fixed 1153 false), (122, .fixed 1154 false)]

def sixTree22Node1 : ShapeUnsat 11 sixTree22Shape sixTree22Fix1 :=
  .leaf sixTree22Combo1 (lpPass_from_elevenFast sixTree22Shape (shapeKnown 11 sixTree22Shape) sixTree22Fix1
    sixTree22Combo1 sixTree22Slots sixTree22Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree22Node1

end UnionClosedBoundary.FiniteMask
