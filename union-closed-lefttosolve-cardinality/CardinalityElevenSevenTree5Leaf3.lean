import CardinalityElevenSevenTree5Data

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sevenTree5Combo3 : ShapeLPCombo 11 := [
  (12, .score 0), (12, .score 1), (8, .score 2), (8, .score 3), (9, .score 4),
  (8, .score 5), (27, .score 7), (17, .score 8), (23, .union 46 29), (133, .union 131 15),
  (141, .union 131 23), (135, .union 131 27), (38, .union 131 29), (173, .union 131 30), (71, .union 131 31),
  (125, .union 131 39), (133, .union 131 43), (134, .union 131 45), (45, .union 131 46), (86, .union 131 47),
  (141, .union 131 51), (94, .union 131 53), (101, .union 131 54), (78, .union 131 55), (173, .union 131 57),
  (38, .union 131 58), (71, .union 131 59), (211, .union 131 60), (117, .union 131 61), (117, .union 131 62),
  (39, .union 133 29), (73, .union 134 58), (8, .union 145 29), (54, .union 145 140), (7, .union 161 148),
  (73, .union 162 148), (12, .union 166 148), (3, .union 193 39), (20, .union 196 29), (33, .union 208 46),
  (78, .union 208 54), (4, .union 230 131), (43, .union 236 131), (17, .union 240 193), (89, .union 240 194),
  (78, .union 242 131), (36, .union 244 131), (28, .union 248 131), (69, .union 1792 138), (44, .union 1792 140),
  (89, .union 1792 152), (79, .union 1792 196), (24, .union 1793 39), (2, .union 1793 145), (45, .union 1793 172),
  (112, .union 1793 232), (44, .union 1794 29), (18, .union 1794 45), (32, .union 1794 184), (118, .union 1794 228),
  (111, .union 1795 204), (61, .union 1796 58), (12, .union 1796 165), (105, .union 1796 193), (101, .union 1796 200),
  (98, .union 1797 168), (94, .union 1797 224), (34, .union 1798 45), (46, .union 1798 164), (80, .union 1798 198),
  (11, .union 1799 43), (35, .union 1799 208), (29, .union 1799 225), (64, .union 1800 146), (6, .union 1800 170),
  (24, .union 1800 197), (74, .union 1800 202), (106, .union 1800 212), (68, .union 1801 209), (68, .union 1801 210),
  (38, .union 1801 225), (1, .union 1802 161), (6, .union 1802 169), (50, .union 1802 200), (31, .union 1802 216),
  (62, .union 1802 224), (11, .union 1803 46), (56, .union 1803 196), (49, .union 1804 176), (38, .union 1804 180),
  (43, .union 1804 1795), (44, .union 1805 176), (37, .union 1805 194), (74, .union 1808 201), (1, .union 1808 204),
  (69, .union 1808 216), (80, .union 1808 226), (41, .union 1809 1798), (122, .union 1809 1806), (84, .union 1810 53),
  (42, .union 1810 195), (1, .union 1811 148), (57, .union 1811 164), (59, .union 1812 1804), (12, .union 1813 1810),
  (73, .union 1814 46), (40, .union 1814 161), (51, .union 1816 1804), (174, .union 1816 1812), (3, .union 1817 43),
  (56, .union 1817 197), (49, .union 1818 1793), (41, .union 1818 1805), (15, .union 1818 1809), (444, .union 1820 131),
  (247, .union 1824 131), (32, .union 1824 156), (84, .union 1825 131), (34, .union 1825 133), (40, .union 1825 137),
  (43, .union 1825 1802), (14, .union 1826 15), (28, .union 1826 137), (6, .union 1826 141), (6, .union 1826 142),
  (101, .union 1826 1813), (45, .union 1826 1817), (13, .union 1827 225), (9, .union 1827 1797), (43, .union 1827 1808),
  (10, .union 1827 1810), (248, .union 1828 131), (131, .union 1829 131), (131, .union 1830 131), (241, .union 1832 131),
  (122, .union 1833 131), (122, .union 1834 131), (177, .union 1836 131), (21, .union 1837 1810), (21, .union 1838 1801),
  (233, .union 1840 131), (113, .union 1841 131), (113, .union 1842 131), (168, .union 1844 131), (4, .union 1845 229),
  (6, .union 1845 241), (10, .union 1846 1793), (160, .union 1848 131), (28, .union 1852 220), (101, .union 1920 131),
  (29, .union 1924 131), (22, .union 1928 131), (14, .union 1936 131), (29, .union 1952 1794), (112, .union 1984 131),
  (105, .union 1988 131), (17, .union 1992 1810), (8, .union 2000 1809), (26, .union 2016 161), (1100, .known 2047),
  (753, .known 2046), (753, .known 2045), (842, .known 2043), (828, .known 2039), (813, .known 2031),
  (842, .known 2015), (1000, .known 1983), (183, .fixed 7 false), (178, .fixed 11 false), (208, .fixed 13 false),
  (208, .fixed 14 false), (173, .fixed 19 false), (203, .fixed 21 false), (203, .fixed 22 false), (198, .fixed 25 false),
  (198, .fixed 26 false), (228, .fixed 28 false), (183, .fixed 35 false), (212, .fixed 37 false), (212, .fixed 38 false),
  (208, .fixed 41 false), (208, .fixed 42 false), (237, .fixed 44 false), (203, .fixed 49 false), (203, .fixed 50 false),
  (232, .fixed 52 false), (228, .fixed 56 false), (5615, .fixed 131 true)]

def sevenTree5Node3 : ShapeUnsat 11 sevenTree5Shape sevenTree5Fix3 :=
  .leaf sevenTree5Combo3 (lpPass_from_elevenFast sevenTree5Shape (shapeKnown 11 sevenTree5Shape) sevenTree5Fix3
    sevenTree5Combo3 sevenTree5Slots sevenTree5Slots_ok (by decide +kernel) (by decide +kernel))

#print axioms sevenTree5Node3

end UnionClosedBoundary.FiniteMask
