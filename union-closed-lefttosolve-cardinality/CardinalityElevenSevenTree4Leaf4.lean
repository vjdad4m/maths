import CardinalityElevenSevenTree4Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree4Combo4 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (20, .score 7), (27, .score 10), (44, .union 135 55), (65, .union 139 23),
  (14, .union 139 54), (8, .union 141 29), (74, .union 141 46), (8, .union 142 15), (12, .union 142 27),
  (8, .union 142 46), (47, .union 142 47), (42, .union 147 57), (40, .union 147 59), (56, .union 149 45),
  (27, .union 149 46), (8, .union 150 23), (46, .union 150 51), (20, .union 150 57), (8, .union 150 142),
  (8, .union 153 27), (27, .union 154 29), (46, .union 154 53), (30, .union 156 31), (44, .union 156 47),
  (8, .union 156 60), (13, .union 163 47), (36, .union 163 57), (44, .union 165 55), (37, .union 166 60),
  (8, .union 166 165), (56, .union 169 61), (34, .union 170 23), (8, .union 170 58), (17, .union 170 62),
  (8, .union 170 169), (8, .union 172 45), (28, .union 172 54), (58, .union 177 31), (8, .union 177 165),
  (16, .union 177 170), (8, .union 178 163), (53, .union 180 43), (8, .union 180 178), (8, .union 184 57),
  (52, .union 184 62), (23, .union 184 165), (44, .union 195 45), (45, .union 195 61), (123, .union 197 51),
  (17, .union 198 58), (132, .union 198 60), (7, .union 199 47), (27, .union 199 62), (19, .union 199 166),
  (96, .union 201 30), (66, .union 201 178), (19, .union 202 46), (22, .union 203 180), (36, .union 204 57),
  (19, .union 204 169), (19, .union 206 30), (38, .union 206 57), (19, .union 206 199), (11, .union 209 53),
  (19, .union 209 163), (19, .union 209 202), (43, .union 210 43), (19, .union 210 199), (65, .union 210 205),
  (1, .union 211 204), (39, .union 212 39), (85, .union 212 43), (19, .union 212 172), (19, .union 212 205),
  (72, .union 213 45), (14, .union 213 62), (71, .union 214 59), (19, .union 214 166), (55, .union 225 220),
  (9, .union 226 15), (23, .union 228 27), (103, .union 232 15), (14, .union 232 30), (19, .union 233 226),
  (54, .union 241 218), (8, .union 241 228), (18, .union 242 15), (19, .union 248 225), (19, .union 248 226),
  (7, .union 1031 29), (10, .union 1031 226), (18, .union 1035 232), (1, .union 1037 31), (17, .union 1037 227),
  (18, .union 1038 225), (18, .union 1043 46), (18, .union 1045 46), (11, .union 1046 61), (7, .union 1046 163),
  (18, .union 1049 220), (18, .union 1050 232), (18, .union 1052 229), (18, .union 1059 229), (18, .union 1061 220),
  (18, .union 1062 227), (11, .union 1065 15), (7, .union 1065 63), (18, .union 1066 15), (18, .union 1068 58),
  (18, .union 1073 227), (18, .union 1074 227), (18, .union 1076 227), (18, .union 1080 241), (11, .union 1153 229),
  (11, .union 1154 229), (11, .union 1156 229), (11, .union 1160 15), (11, .union 1168 229), (11, .union 1184 30),
  (7, .union 1216 229), (66, .union 1216 230), (23, .union 1792 55), (27, .union 1792 172), (71, .union 1792 233),
  (90, .union 1792 244), (137, .union 1793 27), (40, .union 1793 30), (137, .union 1794 39), (11, .union 1794 51),
  (29, .union 1794 54), (108, .union 1795 216), (36, .union 1796 217), (66, .union 1796 226), (75, .union 1796 228),
  (57, .union 1797 228), (51, .union 1797 240), (108, .union 1798 240), (3, .union 1799 226), (137, .union 1800 29),
  (29, .union 1800 58), (11, .union 1800 232), (72, .union 1801 225), (36, .union 1801 226), (36, .union 1802 218),
  (72, .union 1802 242), (3, .union 1803 39), (54, .union 1804 216), (54, .union 1804 217), (3, .union 1805 205),
  (1, .union 1806 212), (2, .union 1806 230), (39, .union 1808 197), (53, .union 1808 204), (85, .union 1808 211),
  (9, .union 1809 23), (1, .union 1809 62), (65, .union 1809 195), (33, .union 1809 210), (14, .union 1810 198),
  (94, .union 1810 202), (3, .union 1811 227), (54, .union 1812 204), (54, .union 1812 209), (3, .union 1813 211),
  (3, .union 1814 195), (21, .union 1816 31), (87, .union 1816 236), (3, .union 1817 205), (3, .union 1818 60),
  (3, .union 1820 240), (123, .union 1824 53), (54, .union 1824 153), (17, .union 1825 46), (38, .union 1825 135),
  (52, .union 1825 248), (9, .union 1826 154), (31, .union 1826 202), (68, .union 1826 203), (3, .union 1827 210),
  (108, .union 1828 54), (3, .union 1829 195), (3, .union 1830 15), (108, .union 1832 58), (3, .union 1833 229),
  (3, .union 1834 23), (3, .union 1836 234), (21, .union 1840 230), (87, .union 1840 234), (3, .union 1841 195),
  (3, .union 1842 139), (3, .union 1844 213), (3, .union 1848 236), (20, .union 1920 153), (60, .union 1920 209),
  (61, .union 1984 23), (15, .union 1984 206), (11, .union 1984 241), (1100, .known 2047), (813, .known 2046),
  (813, .known 2045), (813, .known 2043), (813, .known 2039), (813, .known 2031), (813, .known 2015),
  (1000, .known 1983), (213, .fixed 7 false), (213, .fixed 11 false), (213, .fixed 13 false), (213, .fixed 14 false),
  (213, .fixed 19 false), (213, .fixed 21 false), (213, .fixed 22 false), (213, .fixed 25 false), (213, .fixed 26 false),
  (213, .fixed 28 false), (213, .fixed 35 false), (213, .fixed 37 false), (213, .fixed 38 false), (213, .fixed 41 false),
  (213, .fixed 42 false), (213, .fixed 44 false), (213, .fixed 49 false), (213, .fixed 50 false), (213, .fixed 52 false),
  (213, .fixed 56 false), (137, .fixed 131 false), (137, .fixed 133 false), (137, .fixed 134 false), (137, .fixed 137 false),
  (137, .fixed 138 false), (137, .fixed 140 false), (137, .fixed 145 false), (137, .fixed 146 false), (137, .fixed 148 false),
  (137, .fixed 152 false), (137, .fixed 161 false), (137, .fixed 162 false), (137, .fixed 164 false), (137, .fixed 168 false),
  (137, .fixed 176 false), (87, .fixed 1027 false), (87, .fixed 1029 false), (87, .fixed 1030 false), (87, .fixed 1033 false),
  (87, .fixed 1034 false), (87, .fixed 1036 false), (87, .fixed 1041 false), (87, .fixed 1042 false), (87, .fixed 1044 false),
  (87, .fixed 1048 false), (87, .fixed 1057 false), (87, .fixed 1058 false), (87, .fixed 1060 false), (87, .fixed 1064 false),
  (87, .fixed 1072 false), (200, .fixed 193 false), (200, .fixed 194 false), (200, .fixed 196 false), (200, .fixed 200 false),
  (200, .fixed 208 false), (200, .fixed 224 false)]

def sevenTree4Node4 : ShapeUnsat 11 sevenTree4Shape sevenTree4Fix4 :=
  .leaf sevenTree4Combo4 (lpPass_from_elevenFast sevenTree4Shape (shapeKnown 11 sevenTree4Shape) sevenTree4Fix4
    sevenTree4Combo4 sevenTree4Slots sevenTree4Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree4Node4

end UnionClosedBoundary.FiniteMask
