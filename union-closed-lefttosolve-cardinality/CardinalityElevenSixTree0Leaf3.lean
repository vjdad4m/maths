import CardinalityElevenSixTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree0Combo3 : ShapeLPCombo 11 := [
  (9, .score 0), (9, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (19, .score 6), (26, .score 10), (6, .union 53 47), (14, .union 62 61),
  (24, .union 195 15), (7, .union 195 23), (3, .union 195 29), (24, .union 195 51), (108, .union 195 57),
  (24, .union 197 39), (80, .union 197 43), (7, .union 197 46), (54, .union 197 58), (33, .union 198 27),
  (41, .union 198 43), (90, .union 198 51), (17, .union 199 23), (45, .union 199 46), (27, .union 199 60),
  (24, .union 201 45), (44, .union 201 51), (24, .union 201 57), (74, .union 201 60), (24, .union 202 27),
  (24, .union 202 46), (117, .union 202 53), (65, .union 203 30), (24, .union 203 43), (22, .union 204 53),
  (86, .union 204 54), (33, .union 204 57), (24, .union 204 60), (24, .union 205 29), (65, .union 205 30),
  (89, .union 206 58), (14, .union 209 39), (45, .union 209 45), (82, .union 209 46), (24, .union 209 53),
  (24, .union 210 30), (69, .union 210 39), (22, .union 210 43), (24, .union 210 54), (24, .union 210 58),
  (8, .union 211 15), (82, .union 211 45), (18, .union 1031 212), (18, .union 1035 218), (18, .union 1037 232),
  (18, .union 1038 212), (18, .union 1043 216), (18, .union 1045 216), (8, .union 1046 216), (10, .union 1046 229),
  (18, .union 1049 213), (18, .union 1050 229), (18, .union 1052 213), (18, .union 1059 218), (18, .union 1061 248),
  (18, .union 1062 229), (18, .union 1065 226), (18, .union 1066 225), (18, .union 1068 220), (18, .union 1073 236),
  (12, .union 1074 15), (6, .union 1074 213), (18, .union 1076 232), (18, .union 1080 233), (88, .union 1216 234),
  (16, .union 1217 214), (15, .union 1218 229), (15, .union 1220 60), (15, .union 1224 213), (15, .union 1232 15),
  (15, .union 1248 60), (8, .union 1792 213), (80, .union 1792 225), (123, .union 1792 228), (8, .union 1792 236),
  (114, .union 1793 232), (71, .union 1793 233), (111, .union 1794 27), (60, .union 1794 39), (13, .union 1794 45),
  (49, .union 1795 55), (64, .union 1795 240), (23, .union 1796 31), (76, .union 1796 216), (85, .union 1796 217),
  (24, .union 1797 213), (89, .union 1797 241), (83, .union 1798 47), (30, .union 1798 226), (4, .union 1799 226),
  (144, .union 1800 23), (10, .union 1800 51), (15, .union 1800 212), (15, .union 1800 232), (12, .union 1801 30),
  (53, .union 1801 54), (3, .union 1801 57), (44, .union 1801 218), (73, .union 1802 214), (40, .union 1802 216),
  (4, .union 1803 46), (71, .union 1804 220), (42, .union 1804 228), (4, .union 1805 225), (4, .union 1806 218),
  (141, .union 1808 29), (43, .union 1808 55), (74, .union 1809 61), (39, .union 1809 240), (77, .union 1810 62),
  (35, .union 1810 225), (4, .union 1811 227), (24, .union 1812 229), (89, .union 1812 230), (4, .union 1813 240),
  (4, .union 1814 216), (101, .union 1816 15), (11, .union 1816 31), (4, .union 1817 15), (4, .union 1818 217),
  (4, .union 1820 60), (58, .union 1824 31), (57, .union 1824 240), (68, .union 1824 242), (113, .union 1825 212),
  (1, .union 1826 234), (23, .union 1826 236), (89, .union 1826 244), (4, .union 1827 46), (28, .union 1828 225),
  (85, .union 1828 227), (4, .union 1829 229), (4, .union 1830 15), (92, .union 1832 59), (20, .union 1832 242),
  (4, .union 1833 61), (4, .union 1834 47), (4, .union 1836 45), (113, .union 1840 226), (4, .union 1841 60),
  (4, .union 1842 218), (4, .union 1844 54), (4, .union 1848 60), (39, .union 1984 236), (70, .union 1984 248),
  (1, .union 1985 43), (1100, .known 2047), (807, .known 2046), (806, .known 2045), (806, .known 2043),
  (806, .known 2039), (806, .known 2031), (806, .known 2015), (206, .fixed 7 false), (206, .fixed 11 false),
  (206, .fixed 13 false), (206, .fixed 14 false), (206, .fixed 19 false), (206, .fixed 21 false), (206, .fixed 22 false),
  (206, .fixed 25 false), (206, .fixed 26 false), (206, .fixed 28 false), (206, .fixed 35 false), (206, .fixed 37 false),
  (206, .fixed 38 false), (206, .fixed 41 false), (206, .fixed 42 false), (206, .fixed 44 false), (206, .fixed 49 false),
  (206, .fixed 50 false), (206, .fixed 52 false), (206, .fixed 56 false), (90, .fixed 1027 false), (90, .fixed 1029 false),
  (90, .fixed 1030 false), (90, .fixed 1033 false), (90, .fixed 1034 false), (90, .fixed 1036 false), (90, .fixed 1041 false),
  (90, .fixed 1042 false), (90, .fixed 1044 false), (90, .fixed 1048 false), (90, .fixed 1057 false), (90, .fixed 1058 false),
  (90, .fixed 1060 false), (90, .fixed 1064 false), (90, .fixed 1072 false), (204, .fixed 193 false), (204, .fixed 194 false),
  (204, .fixed 196 false), (204, .fixed 200 false), (204, .fixed 208 false), (204, .fixed 224 false)]

def sixTree0Node3 : ShapeUnsat 11 sixTree0Shape sixTree0Fix3 :=
  .leaf sixTree0Combo3 (lpPass_from_elevenFast sixTree0Shape (shapeKnown 11 sixTree0Shape) sixTree0Fix3
    sixTree0Combo3 sixTree0Slots sixTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree0Node3

end UnionClosedBoundary.FiniteMask
