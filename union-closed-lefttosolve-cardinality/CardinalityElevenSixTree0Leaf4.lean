import CardinalityElevenSixTree0Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixTree0Combo4 : ShapeLPCombo 11 := [
  (9, .score 0), (8, .score 1), (9, .score 2), (9, .score 3), (9, .score 4),
  (9, .score 5), (28, .score 6), (19, .score 10), (176, .union 193 30), (107, .union 193 31),
  (129, .union 193 45), (176, .union 193 46), (107, .union 193 47), (129, .union 193 53), (172, .union 193 54),
  (111, .union 193 55), (172, .union 193 58), (111, .union 193 59), (182, .union 193 60), (107, .union 193 61),
  (407, .union 193 62), (86, .union 195 39), (3, .union 195 51), (38, .union 196 39), (13, .union 197 58),
  (54, .union 198 23), (15, .union 200 43), (129, .union 200 57), (65, .union 201 27), (13, .union 201 54),
  (7, .union 201 63), (47, .union 204 15), (37, .union 204 51), (121, .union 208 51), (59, .union 210 27),
  (89, .union 1031 193), (20, .union 1035 209), (85, .union 1037 193), (94, .union 1038 193), (89, .union 1043 193),
  (85, .union 1045 193), (94, .union 1046 193), (85, .union 1049 193), (94, .union 1050 193), (33, .union 1052 197),
  (7, .union 1052 218), (89, .union 1059 193), (65, .union 1065 209), (20, .union 1065 224), (33, .union 1066 23),
  (41, .union 1066 198), (3, .union 1066 220), (85, .union 1068 23), (31, .union 1073 29), (54, .union 1073 228),
  (67, .union 1076 43), (85, .union 1080 225), (6, .union 1080 232), (39, .union 1216 43), (34, .union 1216 216),
  (9, .union 1792 46), (18, .union 1792 51), (22, .union 1792 196), (3, .union 1792 202), (22, .union 1792 208),
  (35, .union 1792 210), (22, .union 1792 224), (45, .union 1792 226), (7, .union 1792 230), (28, .union 1792 232),
  (56, .union 1792 1074), (57, .union 1793 232), (7, .union 1793 234), (3, .union 1793 236), (57, .union 1793 240),
  (7, .union 1793 242), (3, .union 1793 244), (3, .union 1793 248), (42, .union 1793 1035), (18, .union 1793 1062),
  (18, .union 1793 1066), (6, .union 1793 1068), (24, .union 1793 1076), (18, .union 1794 15), (121, .union 1794 29),
  (47, .union 1794 53), (17, .union 1794 194), (170, .union 1795 193), (7, .union 1795 206), (18, .union 1795 1052),
  (48, .union 1796 43), (82, .union 1796 193), (87, .union 1796 194), (34, .union 1796 240), (93, .union 1797 193),
  (30, .union 1797 1074), (3, .union 1797 1218), (7, .union 1797 1794), (201, .union 1798 193), (112, .union 1799 193),
  (9, .union 1800 30), (9, .union 1800 39), (24, .union 1800 57), (175, .union 1800 193), (6, .union 1800 204),
  (18, .union 1800 1061), (9, .union 1800 1074), (8, .union 1801 23), (18, .union 1801 27), (17, .union 1801 197),
  (91, .union 1801 212), (50, .union 1801 226), (7, .union 1801 1062), (201, .union 1802 193), (148, .union 1803 193),
  (197, .union 1804 193), (101, .union 1805 224), (114, .union 1806 193), (4, .union 1808 31), (10, .union 1808 43),
  (47, .union 1808 45), (4, .union 1808 47), (175, .union 1808 193), (9, .union 1808 1062), (24, .union 1809 29),
  (9, .union 1809 39), (42, .union 1809 194), (22, .union 1809 197), (57, .union 1809 216), (37, .union 1809 228),
  (201, .union 1810 193), (106, .union 1811 193), (197, .union 1812 193), (8, .union 1813 57), (7, .union 1813 214),
  (26, .union 1813 1035), (60, .union 1813 1062), (114, .union 1814 193), (197, .union 1816 193), (101, .union 1817 193),
  (38, .union 1818 39), (9, .union 1818 196), (67, .union 1818 1061), (109, .union 1820 193), (175, .union 1824 193),
  (75, .union 1824 196), (91, .union 1825 202), (42, .union 1825 1794), (57, .union 1825 1797), (201, .union 1826 193),
  (148, .union 1827 193), (197, .union 1828 193), (158, .union 1829 193), (114, .union 1830 15), (197, .union 1832 193),
  (101, .union 1833 193), (114, .union 1834 193), (109, .union 1836 193), (197, .union 1840 193), (101, .union 1841 193),
  (169, .union 1842 193), (109, .union 1844 193), (109, .union 1848 193), (37, .union 1984 27), (16, .union 1984 57),
  (33, .union 1984 1052), (1100, .known 2047), (801, .known 2046), (822, .known 2045), (814, .known 2043),
  (814, .known 2039), (814, .known 2031), (814, .known 2015), (213, .fixed 7 false), (213, .fixed 11 false),
  (210, .fixed 13 false), (217, .fixed 14 false), (213, .fixed 19 false), (210, .fixed 21 false), (217, .fixed 22 false),
  (210, .fixed 25 false), (217, .fixed 26 false), (214, .fixed 28 false), (213, .fixed 35 false), (210, .fixed 37 false),
  (217, .fixed 38 false), (210, .fixed 41 false), (217, .fixed 42 false), (214, .fixed 44 false), (210, .fixed 49 false),
  (217, .fixed 50 false), (214, .fixed 52 false), (214, .fixed 56 false), (142, .fixed 1027 false), (139, .fixed 1029 false),
  (146, .fixed 1030 false), (139, .fixed 1033 false), (146, .fixed 1034 false), (144, .fixed 1036 false), (139, .fixed 1041 false),
  (146, .fixed 1042 false), (144, .fixed 1044 false), (144, .fixed 1048 false), (139, .fixed 1057 false), (146, .fixed 1058 false),
  (144, .fixed 1060 false), (144, .fixed 1064 false), (144, .fixed 1072 false), (7535, .fixed 193 true)]

def sixTree0Node4 : ShapeUnsat 11 sixTree0Shape sixTree0Fix4 :=
  .leaf sixTree0Combo4 (lpPass_from_elevenFast sixTree0Shape (shapeKnown 11 sixTree0Shape) sixTree0Fix4
    sixTree0Combo4 sixTree0Slots sixTree0Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sixTree0Node4

end UnionClosedBoundary.FiniteMask
