import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Combo5 : ShapeLPCombo 11 := [
  (10, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (8, .score 4),
  (8, .score 5), (28, .score 7), (19, .score 10), (1, .union 135 23), (1, .union 141 139),
  (2, .union 142 15), (4, .union 147 142), (4, .union 149 142), (12, .union 150 23), (4, .union 153 15),
  (134, .union 193 15), (97, .union 193 23), (131, .union 193 27), (131, .union 193 29), (179, .union 193 30),
  (111, .union 193 31), (131, .union 193 39), (131, .union 193 43), (131, .union 193 45), (187, .union 193 46),
  (101, .union 193 47), (127, .union 193 51), (127, .union 193 53), (190, .union 193 54), (85, .union 193 55),
  (127, .union 193 57), (171, .union 193 58), (114, .union 193 59), (171, .union 193 60), (114, .union 193 61),
  (124, .union 193 62), (9, .union 194 60), (12, .union 194 156), (15, .union 194 184), (12, .union 196 154),
  (54, .union 198 57), (8, .union 200 30), (29, .union 200 55), (18, .union 200 58), (15, .union 200 178),
  (15, .union 200 180), (2, .union 201 39), (46, .union 202 53), (46, .union 204 51), (9, .union 208 60),
  (12, .union 208 166), (12, .union 208 170), (12, .union 208 172), (1, .union 208 206), (11, .union 209 39),
  (11, .union 209 47), (34, .union 209 198), (48, .union 210 45), (43, .union 210 204), (48, .union 212 43),
  (43, .union 212 202), (4, .union 214 169), (3, .union 1038 1037), (4, .union 1049 230), (51, .union 1049 1046),
  (43, .union 1050 1037), (3, .union 1052 1031), (21, .union 1052 1043), (16, .union 1061 1046), (72, .union 1061 1052),
  (85, .union 1062 1035), (11, .union 1062 1049), (12, .union 1065 1046), (49, .union 1065 1050), (24, .union 1066 15),
  (39, .union 1073 1037), (48, .union 1073 1066), (22, .union 1074 1049), (91, .union 1076 1038), (8, .union 1076 1065),
  (82, .union 1080 1031), (17, .union 1080 1046), (3, .union 1153 27), (9, .union 1156 1066), (9, .union 1160 1154),
  (11, .union 1168 1066), (4, .union 1216 236), (67, .union 1216 1043), (18, .union 1792 27), (18, .union 1792 29),
  (12, .union 1792 63), (4, .union 1792 165), (6, .union 1792 216), (22, .union 1792 224), (91, .union 1792 226),
  (96, .union 1792 1068), (12, .union 1793 15), (18, .union 1793 23), (18, .union 1793 39), (9, .union 1793 51),
  (9, .union 1793 53), (4, .union 1793 163), (6, .union 1793 177), (50, .union 1793 216), (4, .union 1793 218),
  (4, .union 1793 220), (16, .union 1793 232), (12, .union 1793 240), (7, .union 1793 242), (7, .union 1793 244),
  (7, .union 1793 248), (50, .union 1793 1045), (11, .union 1793 1184), (34, .union 1794 216), (74, .union 1794 224),
  (50, .union 1794 225), (11, .union 1794 232), (82, .union 1794 240), (30, .union 1795 29), (91, .union 1795 228),
  (64, .union 1795 232), (10, .union 1796 27), (17, .union 1799 27), (47, .union 1799 224), (32, .union 1799 225),
  (9, .union 1800 23), (1, .union 1800 225), (42, .union 1800 1797), (200, .union 1800 1798), (42, .union 1801 1796),
  (148, .union 1801 1797), (200, .union 1802 1796), (41, .union 1803 23), (17, .union 1803 39), (38, .union 1803 1045),
  (5, .union 1803 1799), (4, .union 1804 1050), (88, .union 1804 1059), (18, .union 1804 1065), (4, .union 1804 1066),
  (4, .union 1804 1073), (77, .union 1804 1074), (5, .union 1804 1795), (332, .union 1805 193), (513, .union 1806 193),
  (36, .union 1808 193), (89, .union 1808 194), (129, .union 1808 196), (142, .union 1809 193), (50, .union 1809 195),
  (203, .union 1810 193), (105, .union 1811 193), (203, .union 1812 193), (155, .union 1813 193), (117, .union 1814 193),
  (203, .union 1816 193), (105, .union 1817 193), (117, .union 1818 193), (117, .union 1820 193), (101, .union 1824 193),
  (56, .union 1824 200), (97, .union 1824 208), (78, .union 1825 193), (50, .union 1825 197), (34, .union 1825 201),
  (27, .union 1825 209), (4, .union 1825 234), (203, .union 1826 193), (105, .union 1827 193), (203, .union 1828 193),
  (105, .union 1829 193), (117, .union 1830 193), (203, .union 1832 193), (105, .union 1833 193), (117, .union 1834 193),
  (213, .union 1836 193), (206, .union 1840 193), (108, .union 1841 193), (121, .union 1842 193), (121, .union 1844 193),
  (121, .union 1848 193), (17, .union 1920 194), (30, .union 1920 195), (30, .union 1920 197), (38, .union 1984 193),
  (44, .union 1984 201), (1100, .known 2047), (797, .known 2046), (816, .known 2045), (816, .known 2043),
  (816, .known 2039), (822, .known 2031), (822, .known 2015), (1000, .known 1983), (210, .fixed 7 false),
  (210, .fixed 11 false), (210, .fixed 13 false), (216, .fixed 14 false), (212, .fixed 19 false), (212, .fixed 21 false),
  (218, .fixed 22 false), (212, .fixed 25 false), (218, .fixed 26 false), (218, .fixed 28 false), (212, .fixed 35 false),
  (212, .fixed 37 false), (218, .fixed 38 false), (212, .fixed 41 false), (218, .fixed 42 false), (218, .fixed 44 false),
  (214, .fixed 49 false), (220, .fixed 50 false), (220, .fixed 52 false), (220, .fixed 56 false), (73, .fixed 131 false),
  (73, .fixed 133 false), (80, .fixed 134 false), (73, .fixed 137 false), (80, .fixed 138 false), (80, .fixed 140 false),
  (75, .fixed 145 false), (82, .fixed 146 false), (82, .fixed 148 false), (82, .fixed 152 false), (75, .fixed 161 false),
  (82, .fixed 162 false), (82, .fixed 164 false), (82, .fixed 168 false), (84, .fixed 176 false), (139, .fixed 1027 false),
  (139, .fixed 1029 false), (145, .fixed 1030 false), (139, .fixed 1033 false), (145, .fixed 1034 false), (145, .fixed 1036 false),
  (141, .fixed 1041 false), (147, .fixed 1042 false), (147, .fixed 1044 false), (147, .fixed 1048 false), (141, .fixed 1057 false),
  (147, .fixed 1058 false), (147, .fixed 1060 false), (147, .fixed 1064 false), (149, .fixed 1072 false), (7291, .fixed 193 true)]

def sevenTree4Node5 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix5 :=
  .leaf sevenTree4Combo5 (lpPass_from_elevenFast sevenTree4Shape (shapeKnown 11 sevenTree4Shape) sevenTree4Fix5
    sevenTree4Combo5 sevenTree4Slots sevenTree4Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree4Node5

end UnionClosedBoundary.FiniteMask
