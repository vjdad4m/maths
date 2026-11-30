import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Combo6 : ShapeLPCombo 11 := [
  (14, .score 0), (14, .score 1), (8, .score 2), (7, .score 3), (7, .score 4),
  (7, .score 5), (19, .score 7), (25, .score 10), (12, .union 135 15), (53, .union 142 141),
  (19, .union 147 142), (16, .union 149 15), (18, .union 149 139), (4, .union 150 15), (24, .union 150 141),
  (44, .union 150 149), (83, .union 153 15), (86, .union 193 43), (87, .union 193 62), (45, .union 194 59),
  (8, .union 194 180), (38, .union 195 180), (53, .union 196 39), (1, .union 196 45), (9, .union 196 46),
  (11, .union 196 51), (6, .union 196 62), (20, .union 197 59), (79, .union 197 178), (74, .union 198 45),
  (4, .union 199 180), (55, .union 200 47), (15, .union 200 51), (46, .union 200 53), (11, .union 200 54),
  (67, .union 201 180), (61, .union 201 198), (21, .union 202 180), (35, .union 204 195), (55, .union 208 46),
  (85, .union 208 51), (70, .union 209 202), (76, .union 209 206), (42, .union 210 197), (16, .union 210 201),
  (83, .union 210 205), (12, .union 211 204), (44, .union 212 55), (9, .union 212 195), (1, .union 212 201),
  (9, .union 212 202), (11, .union 212 203), (44, .union 213 194), (40, .union 213 202), (45, .union 214 39),
  (33, .union 214 43), (2, .union 1027 15), (118, .union 1027 23), (147, .union 1027 29), (37, .union 1027 31),
  (6, .union 1027 43), (68, .union 1027 45), (114, .union 1027 46), (2, .union 1027 47), (14, .union 1027 51),
  (168, .union 1027 54), (14, .union 1027 55), (72, .union 1027 57), (184, .union 1027 58), (243, .union 1027 60),
  (137, .union 1027 61), (38, .union 1027 62), (137, .union 1027 156), (19, .union 1027 163), (78, .union 1027 165),
  (72, .union 1027 166), (83, .union 1027 169), (78, .union 1027 170), (137, .union 1027 172), (84, .union 1027 177),
  (143, .union 1027 184), (205, .union 1027 216), (91, .union 1027 217), (84, .union 1027 218), (156, .union 1027 220),
  (220, .union 1027 224), (100, .union 1027 226), (200, .union 1027 228), (205, .union 1027 232), (91, .union 1027 233),
  (206, .union 1027 240), (92, .union 1027 241), (85, .union 1027 242), (157, .union 1027 244), (164, .union 1027 248),
  (81, .union 1033 229), (19, .union 1034 230), (58, .union 1034 236), (123, .union 1036 1027), (16, .union 1038 1027),
  (82, .union 1041 236), (56, .union 1042 154), (7, .union 1042 157), (12, .union 1042 227), (3, .union 1042 229),
  (59, .union 1044 230), (22, .union 1045 1027), (128, .union 1048 1027), (16, .union 1049 236), (6, .union 1049 1027),
  (81, .union 1052 1027), (8, .union 1058 154), (65, .union 1058 1044), (5, .union 1058 1050), (101, .union 1060 1027),
  (22, .union 1061 1027), (17, .union 1062 1027), (128, .union 1064 1027), (13, .union 1065 154), (6, .union 1065 1049),
  (81, .union 1068 1027), (66, .union 1072 1027), (60, .union 1072 1029), (2, .union 1072 1030), (29, .union 1073 1027),
  (23, .union 1074 1027), (82, .union 1076 1027), (17, .union 1080 1029), (71, .union 1080 1030), (40, .union 1156 1027),
  (45, .union 1160 1027), (45, .union 1168 1027), (45, .union 1184 1027), (94, .union 1216 1027), (43, .union 1224 1027),
  (44, .union 1232 1027), (1, .union 1792 23), (36, .union 1792 29), (9, .union 1792 30), (21, .union 1792 39),
  (15, .union 1792 45), (91, .union 1792 57), (41, .union 1792 226), (10, .union 1792 1060), (85, .union 1793 30),
  (68, .union 1793 53), (84, .union 1794 30), (20, .union 1794 45), (44, .union 1794 53), (20, .union 1795 31),
  (125, .union 1796 27), (27, .union 1796 53), (27, .union 1796 57), (6, .union 1798 45), (146, .union 1800 225),
  (66, .union 1800 1797), (44, .union 1801 1248), (29, .union 1801 1796), (26, .union 1801 1797), (12, .union 1802 1060),
  (80, .union 1802 1798), (18, .union 1804 1050), (82, .union 1804 1057), (5, .union 1804 1065), (22, .union 1804 1066),
  (38, .union 1804 1220), (130, .union 1805 1027), (81, .union 1806 1027), (60, .union 1808 196), (153, .union 1808 204),
  (100, .union 1809 212), (72, .union 1810 194), (21, .union 1810 212), (165, .union 1812 1027), (10, .union 1813 1027),
  (2, .union 1814 1027), (172, .union 1816 1027), (18, .union 1817 1027), (10, .union 1818 1027), (95, .union 1820 1027),
  (74, .union 1824 196), (65, .union 1824 200), (64, .union 1824 208), (10, .union 1824 1027), (16, .union 1825 208),
  (84, .union 1825 234), (28, .union 1826 200), (66, .union 1826 1027), (176, .union 1828 1027), (10, .union 1829 1027),
  (2, .union 1830 1027), (172, .union 1832 1027), (18, .union 1833 1027), (10, .union 1834 1027), (95, .union 1836 1027),
  (5, .union 1840 212), (168, .union 1840 1027), (19, .union 1841 1027), (11, .union 1842 1027), (96, .union 1844 1027),
  (104, .union 1848 1027), (106, .union 1920 1027), (35, .union 1924 1027), (42, .union 1928 1027), (43, .union 1936 1027),
  (43, .union 1952 1027), (119, .union 1984 1027), (40, .union 1992 1027), (21, .union 2000 1037), (17, .union 2000 1046),
  (3, .union 2000 1065), (1100, .known 2047), (715, .known 2046), (702, .known 2045), (840, .known 2043),
  (853, .known 2039), (855, .known 2031), (855, .known 2015), (1000, .known 1983), (152, .fixed 7 false),
  (157, .fixed 11 false), (202, .fixed 13 false), (198, .fixed 14 false), (157, .fixed 19 false), (203, .fixed 21 false),
  (199, .fixed 22 false), (207, .fixed 25 false), (203, .fixed 26 false), (249, .fixed 28 false), (157, .fixed 35 false),
  (203, .fixed 37 false), (199, .fixed 38 false), (207, .fixed 41 false), (203, .fixed 42 false), (249, .fixed 44 false),
  (208, .fixed 49 false), (204, .fixed 50 false), (250, .fixed 52 false), (254, .fixed 56 false), (74, .fixed 131 false),
  (120, .fixed 133 false), (116, .fixed 134 false), (124, .fixed 137 false), (120, .fixed 138 false), (166, .fixed 140 false),
  (125, .fixed 145 false), (121, .fixed 146 false), (167, .fixed 148 false), (171, .fixed 152 false), (125, .fixed 161 false),
  (121, .fixed 162 false), (167, .fixed 164 false), (171, .fixed 168 false), (172, .fixed 176 false), (7569, .fixed 1027 true)]

def sevenTree4Node6 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix6 :=
  .leaf sevenTree4Combo6 (lpPass_from_elevenFast sevenTree4Shape (shapeKnown 11 sevenTree4Shape) sevenTree4Fix6
    sevenTree4Combo6 sevenTree4Slots sevenTree4Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree4Node6

end UnionClosedBoundary.FiniteMask
