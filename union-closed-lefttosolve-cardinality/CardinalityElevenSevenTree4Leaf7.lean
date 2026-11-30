import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Combo7 : ShapeLPCombo 11 := [
  (15, .score 0), (13, .score 1), (6, .score 2), (6, .score 3), (6, .score 4),
  (6, .score 5), (28, .score 7), (20, .score 10), (124, .union 131 15), (124, .union 131 27),
  (91, .union 131 30), (92, .union 131 31), (5, .union 131 39), (30, .union 131 43), (198, .union 131 45),
  (38, .union 131 47), (5, .union 131 51), (88, .union 131 53), (92, .union 131 55), (134, .union 131 58),
  (92, .union 131 59), (283, .union 131 60), (121, .union 131 62), (53, .union 133 57), (46, .union 134 46),
  (53, .union 137 29), (73, .union 138 54), (32, .union 140 58), (59, .union 140 61), (26, .union 142 131),
  (48, .union 145 53), (5, .union 145 134), (1, .union 145 140), (46, .union 146 54), (27, .union 146 140),
  (119, .union 148 131), (26, .union 150 131), (63, .union 152 53), (37, .union 152 54), (19, .union 152 134),
  (26, .union 154 131), (4, .union 156 57), (81, .union 156 131), (119, .union 164 131), (26, .union 166 131),
  (119, .union 168 131), (29, .union 172 131), (119, .union 176 131), (26, .union 178 131), (85, .union 180 131),
  (38, .union 184 131), (46, .union 184 162), (96, .union 193 46), (27, .union 194 23), (27, .union 194 43),
  (58, .union 194 57), (4, .union 194 58), (78, .union 196 29), (83, .union 196 131), (54, .union 197 58),
  (55, .union 198 46), (25, .union 198 61), (56, .union 200 23), (22, .union 200 29), (83, .union 200 131),
  (54, .union 201 47), (80, .union 202 61), (139, .union 204 131), (20, .union 206 131), (36, .union 208 30),
  (110, .union 208 39), (18, .union 209 51), (33, .union 209 54), (3, .union 209 131), (80, .union 210 131),
  (139, .union 212 131), (20, .union 214 131), (139, .union 216 131), (20, .union 218 131), (92, .union 220 131),
  (97, .union 224 30), (65, .union 224 62), (27, .union 225 46), (39, .union 226 57), (10, .union 226 62),
  (139, .union 228 131), (20, .union 230 131), (139, .union 232 131), (20, .union 234 131), (92, .union 236 131),
  (139, .union 240 131), (20, .union 242 131), (92, .union 244 131), (92, .union 248 131), (65, .union 1027 131),
  (111, .union 1029 131), (131, .union 1030 131), (15, .union 1031 131), (111, .union 1033 131), (131, .union 1034 131),
  (15, .union 1035 131), (177, .union 1036 131), (74, .union 1037 131), (100, .union 1038 131), (111, .union 1041 131),
  (131, .union 1042 131), (15, .union 1043 131), (177, .union 1044 131), (74, .union 1045 131), (100, .union 1046 131),
  (177, .union 1048 131), (74, .union 1049 131), (100, .union 1050 131), (159, .union 1052 131), (111, .union 1057 131),
  (131, .union 1058 131), (15, .union 1059 131), (177, .union 1060 131), (74, .union 1061 131), (100, .union 1062 131),
  (177, .union 1064 131), (74, .union 1065 131), (100, .union 1066 131), (159, .union 1068 131), (45, .union 1070 131),
  (177, .union 1072 131), (74, .union 1073 131), (100, .union 1074 131), (159, .union 1076 131), (45, .union 1078 131),
  (159, .union 1080 131), (13, .union 1081 131), (45, .union 1082 131), (117, .union 1084 131), (7, .union 1156 43),
  (16, .union 1156 172), (23, .union 1168 43), (23, .union 1184 131), (65, .union 1216 131), (14, .union 1224 43),
  (15, .union 1232 43), (234, .union 1792 131), (27, .union 1792 162), (24, .union 1793 39), (92, .union 1793 51),
  (56, .union 1794 23), (15, .union 1794 27), (15, .union 1794 43), (43, .union 1794 57), (51, .union 1794 131),
  (28, .union 1794 225), (44, .union 1795 29), (30, .union 1795 226), (15, .union 1796 15), (24, .union 1796 51),
  (203, .union 1796 131), (26, .union 1796 170), (55, .union 1797 131), (170, .union 1798 131), (268, .union 1800 131),
  (21, .union 1801 63), (40, .union 1801 172), (2, .union 1801 1224), (161, .union 1802 131), (9, .union 1802 1797),
  (250, .union 1804 131), (85, .union 1805 131), (122, .union 1806 131), (199, .union 1808 131), (53, .union 1808 161),
  (15, .union 1808 1248), (34, .union 1809 54), (90, .union 1809 131), (16, .union 1809 208), (139, .union 1810 131),
  (23, .union 1810 1160), (15, .union 1810 1220), (250, .union 1812 131), (85, .union 1813 131), (122, .union 1814 131),
  (250, .union 1816 131), (85, .union 1817 131), (122, .union 1818 131), (207, .union 1820 131), (268, .union 1824 131),
  (146, .union 1825 131), (14, .union 1826 131), (74, .union 1826 1797), (83, .union 1826 1801), (6, .union 1826 1809),
  (250, .union 1828 131), (85, .union 1829 131), (122, .union 1830 131), (250, .union 1832 131), (85, .union 1833 131),
  (122, .union 1834 131), (207, .union 1836 131), (250, .union 1840 131), (85, .union 1841 131), (122, .union 1842 131),
  (207, .union 1844 131), (207, .union 1848 131), (3, .union 1920 134), (66, .union 1920 1793), (8, .union 1924 1797),
  (8, .union 1928 1798), (8, .union 1936 1802), (8, .union 1952 43), (74, .union 1984 131), (1100, .known 2047),
  (676, .known 2046), (736, .known 2045), (873, .known 2043), (873, .known 2039), (873, .known 2031),
  (873, .known 2015), (1000, .known 1983), (161, .fixed 7 false), (161, .fixed 11 false), (207, .fixed 13 false),
  (227, .fixed 14 false), (161, .fixed 19 false), (207, .fixed 21 false), (227, .fixed 22 false), (207, .fixed 25 false),
  (227, .fixed 26 false), (273, .fixed 28 false), (161, .fixed 35 false), (207, .fixed 37 false), (227, .fixed 38 false),
  (207, .fixed 41 false), (227, .fixed 42 false), (273, .fixed 44 false), (207, .fixed 49 false), (227, .fixed 50 false),
  (273, .fixed 52 false), (273, .fixed 56 false), (13759, .fixed 131 true)]

def sevenTree4Node7 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix7 :=
  .leaf sevenTree4Combo7 (lpPass_from_elevenFast sevenTree4Shape (shapeKnown 11 sevenTree4Shape) sevenTree4Fix7
    sevenTree4Combo7 sevenTree4Slots sevenTree4Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree4Node7

end UnionClosedBoundary.FiniteMask
